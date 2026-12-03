import Mathlib
import GaloisGroups.E2E.Interface.Computable
import GaloisGroups.E2E.Interface.Contracts2
import GaloisGroups.E2E.Core.LabApprox
import GaloisGroups.E2E.Core.MatchLabel
import GaloisGroups.E2E.Core.SymSLP
import GaloisGroups.E2E.Core.Values
import GaloisGroups.E2E.Core.LandauCost
import GaloisGroups.E2E.Precision.Separation
import GaloisGroups.E2E.Primitive.Spec
import GaloisGroups.E2E.Primitive.SymPolyNF
import GaloisGroups.E2E.Primitive.RelNF
import GaloisGroups.E2E.Three.AlgCore

/-!
# Shared `K₀` infrastructure, 3-parameter Vandermonde curve, and `PhaseC_HA` contracts
This module provides shared building blocks for `PhaseC_HA` (`F3Alt`, `F3ClB1`, `F3ClBGe2`)
without importing `PolyTools`, `FrontEnd`, `ClassicalCert`, or `WreathLift`:
1. `mkK0P` (`mkK0P_valid`, `mkK0P_size_cost`): base number-field presentation `K₀ = ℚ(α₀)`
   (`α₀ = ℓ 0`).
2. `approxSLPRootsP` (`evalApprox_list_roots_label`, `evalApprox_symPolyNF_roots_label`,
   `approxSLPRootsP_cost`): high-precision SLP root approximations labelling `SymPolyNF.symPolyNFP`
   and general separable `NFPoly`s over `K₀` for `landauLabRelP`.
3. Computable base-`p` coordinate (`zvecEquivFin`) and table-based permutation (`permOfTables`)
   primitives (`Section 1b`).
4. `F_theta_vandermonde_3param`: deterministic 3-parameter Vandermonde curve `(u, w, t)` hitting
   theorem (`M2_TheoremB4_PA_HA.md` §6.1(2)) with explicit polynomial coordinate bounds.
5. `IsSingleExpGalAlg` and `IsPolyOrderCutoffAlg`: parameterized contracts for `Theorem 0.1` and
   the `|G| ≤ n^8` front-end cutoff.
6. Ported algebraic lemmas from `PrimitiveP_BCD.lean` (`universal_tensor_partner_unique`,
   `f3alt_root_scalar_const`) and shared group/arithmetic lemmas (`alternatingGroup_two_trans`,
   `alternatingGroup_two_gen`, `bertrand_imprimitive_dvd_prime`).
-/
namespace GaloisGroups.E2E.Primitive.PhaseC_HA
open Polynomial IntermediateField GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core Equiv
open GaloisGroups.E2E.Primitive

/-! ### Section 1: Computable `K₀` constructor and SLP root-list evaluator -/
/-- Construct the base number field presentation `K₀ = ℚ(α₀)` (`α₀ = ℓ 0`), refining `a[0]`
to root-separation precision `sepPrec f`.
Uncharged local steps:
* `sepPrec f`: arithmetic on `polySize f` and `f.natDegree`, charged by `stepsP (inSize f a)`;
* `c.getD 0 (0, 0)` and `NFData` record construction: constant work after `labApproxP`;
* `labApproxP f a (sepPrec f)` is charged by its oracle queries. -/
def mkK0P (f : ℤ[X]) (a : List (ℚ × ℚ)) : GProg NFData := do
  stepsP (inSize f a)
  let P := sepPrec f
  let c ← labApproxP f a P
  pure ⟨f, c.getD 0 (0, 0), P⟩
/-- Precision exponent for `approxSLPRootsP`: guarantees `slp_err` evaluates each `Q ∈ E` within
`2^{-P}`. -/
def slpRootsEvalPrec (f : ℤ[X]) (E : List (SLP f.natDegree)) (P : ℕ) : ℕ :=
  P + (E.map slpΔ).sum * (polySize f + 4) + 3
/-- Evaluate a list `E` of SLPs over the roots of `f` to rational approximations within `2^{-P}`
of `slpVal ℓ Q` for each `Q ∈ E`.
Uncharged local steps:
* `slpRootsEvalPrec f E P` and `E.map slpMeasure` sum: arithmetic on input sizes, charged by
  `stepsP (f.natDegree + inSize f a + E.length + (E.map slpMeasure).sum + P + 1)`;
* `Q.evalApprox P_eval y` across `Q ∈ E` with `c.getD i (0, 0)` lookups: charged by
  `stepsP ((E.map SLP.size).sum * (c.length + 1) + E.length)`;
* `labApproxP f a P_eval` is charged by its oracle queries. -/
def approxSLPRootsP (f : ℤ[X]) (a : List (ℚ × ℚ)) (P : ℕ)
    (E : List (SLP f.natDegree)) : GProg (List (ℚ × ℚ)) := do
  stepsP (f.natDegree + inSize f a + E.length + (E.map slpMeasure).sum + P + 1)
  let P_eval := slpRootsEvalPrec f E P
  let c ← labApproxP f a P_eval
  stepsP ((E.map SLP.size).sum * (c.length + 1) + E.length)
  let y : Fin f.natDegree → ℚ × ℚ := fun i => c.getD i (0, 0)
  pure (E.map fun Q => Q.evalApprox P_eval y)
/-- Explicit separation precision exponent for the roots of `SymPolyNF.symPolyNFP` on `conjPairs`. -/
def symSepPrec (f : ℤ[X])
    (conjPairs : List (SLP f.natDegree × List (SLP f.natDegree))) : ℕ :=
  let M := (conjPairs.map fun p => p.2.length).sum
  let Δ := conjDelta conjPairs
  (Δ * (polySize f + 2) + 1) * M ^ 2 + 2

section ComputabilityChecks
/-- info: GaloisGroups.E2E.Primitive.PhaseC_HA.mkK0P is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.mkK0P
/-- info: GaloisGroups.E2E.Primitive.PhaseC_HA.slpRootsEvalPrec is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.slpRootsEvalPrec
/-- info: GaloisGroups.E2E.Primitive.PhaseC_HA.approxSLPRootsP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.approxSLPRootsP
/-- info: GaloisGroups.E2E.Primitive.PhaseC_HA.symSepPrec is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.symSepPrec

end ComputabilityChecks

/-! ### Section 1b: Computable base-`p` coordinates and permutation-table primitives -/
/-- Base-`p` encoding of `(Fin m → ℕ)` into `ℕ`. -/
def digitsToNat (p : ℕ) : (m : ℕ) → (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | m + 1, v => v 0 + p * digitsToNat p m (fun i => v i.succ)
theorem digitsToNat_zero (p : ℕ) : ∀ m : ℕ, digitsToNat p m (fun _ => 0) = 0
  | 0 => rfl
  | m + 1 => by simp [digitsToNat, digitsToNat_zero p m]
theorem digitsToNat_lt (p : ℕ) (hp : 1 ≤ p) :
    ∀ (m : ℕ) (v : Fin m → ℕ), (∀ i, v i < p) → digitsToNat p m v < p ^ m
  | 0, _, _ => by simp [digitsToNat]
  | m + 1, v, hv => by
    have hv0 : v 0 < p := hv 0
    have hrec : digitsToNat p m (fun i => v i.succ) < p ^ m :=
      digitsToNat_lt p hp m (fun i => v i.succ) fun i => hv i.succ
    have hmul : v 0 + p * digitsToNat p m (fun i => v i.succ) ≤
        (p - 1) + p * (p ^ m - 1) := by
      have h1 : v 0 ≤ p - 1 := by omega
      have h2 : digitsToNat p m (fun i => v i.succ) ≤ p ^ m - 1 := by omega
      nlinarith
    have hpow : (p - 1) + p * (p ^ m - 1) + 1 = p ^ (m + 1) := by
      have hpm : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
      zify [hp, hpm]; ring
    change v 0 + p * digitsToNat p m (fun i => v i.succ) < p ^ (m + 1)
    omega
/-- Base-`p` decoding of `ℕ` into `(Fin m → ℕ)`. -/
def natToDigits (p : ℕ) : (m : ℕ) → ℕ → Fin m → ℕ
  | 0, _ => Fin.elim0
  | m + 1, x => Fin.cons (x % p) (natToDigits p m (x / p))
theorem natToDigits_lt (p : ℕ) (hp : 0 < p) :
    ∀ (m : ℕ) (x : ℕ) (i : Fin m), natToDigits p m x i < p
  | 0, _, i => Fin.elim0 i
  | m + 1, x, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [natToDigits] using Nat.mod_lt x hp
    · simpa [natToDigits] using natToDigits_lt p hp m (x / p) j
theorem natToDigits_digitsToNat (p : ℕ) (hp : 1 ≤ p) :
    ∀ (m : ℕ) (v : Fin m → ℕ), (∀ i, v i < p) →
      natToDigits p m (digitsToNat p m v) = v
  | 0, _, _ => funext fun i => Fin.elim0 i
  | m + 1, v, hv => by
    funext i
    have hv0 : v 0 < p := hv 0
    have hmod : (v 0 + p * digitsToNat p m (fun j => v j.succ)) % p = v 0 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv0]
    have hdiv : (v 0 + p * digitsToNat p m (fun j => v j.succ)) / p =
        digitsToNat p m (fun j => v j.succ) := by
      rw [Nat.add_mul_div_left _ _ (by omega : 0 < p), Nat.div_eq_of_lt hv0, zero_add]
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [natToDigits, digitsToNat] using hmod
    · have ih := natToDigits_digitsToNat p hp m (fun j => v j.succ) fun j => hv j.succ
      simpa [natToDigits, digitsToNat, hdiv] using congrFun ih j
theorem digitsToNat_natToDigits (p : ℕ) (hp : 1 ≤ p) :
    ∀ (m : ℕ) (x : ℕ), x < p ^ m → digitsToNat p m (natToDigits p m x) = x
  | 0, x, hx => by simp only [pow_zero] at hx; simp [digitsToNat]; omega
  | m + 1, x, hx => by
    have hpow : p ^ (m + 1) = p * p ^ m := by ring
    have hdiv_lt : x / p < p ^ m := by
      rw [hpow] at hx
      exact Nat.div_lt_of_lt_mul hx
    have ih := digitsToNat_natToDigits p hp m (x / p) hdiv_lt
    change x % p + p * digitsToNat p m (natToDigits p m (x / p)) = x
    rw [ih]
    exact Nat.mod_add_div x p
/-- Computable `ZMod p` vector encoding `(Fin m → ZMod p) → Fin (p ^ m)` (for `2 ≤ p`). -/
def zvecToFin (p m : ℕ) (hp : 2 ≤ p) (v : Fin m → ZMod p) : Fin (p ^ m) :=
  ⟨digitsToNat p m (fun i => (v i).val),
    digitsToNat_lt p (by omega) m _ fun i => by
      have : NeZero p := ⟨by omega⟩
      exact ZMod.val_lt (v i)⟩
/-- Computable `ZMod p` vector decoding `Fin (p ^ m) → (Fin m → ZMod p)` (for `2 ≤ p`). -/
def finToZvec (p m : ℕ) (_hp : 2 ≤ p) (x : Fin (p ^ m)) : Fin m → ZMod p :=
  fun i => ((natToDigits p m x.1 i : ℕ) : ZMod p)
theorem finToZvec_zvecToFin (p m : ℕ) (hp : 2 ≤ p) (v : Fin m → ZMod p) :
    finToZvec p m hp (zvecToFin p m hp v) = v := by
  have : NeZero p := ⟨by omega⟩
  funext i
  simp only [finToZvec, zvecToFin]
  have h := congrFun (natToDigits_digitsToNat p (by omega) m (fun j => (v j).val)
    fun j => ZMod.val_lt (v j)) i
  rw [h, ZMod.natCast_zmod_val]
theorem zvecToFin_finToZvec (p m : ℕ) (hp : 2 ≤ p) (x : Fin (p ^ m)) :
    zvecToFin p m hp (finToZvec p m hp x) = x := by
  have : NeZero p := ⟨by omega⟩
  apply Fin.ext
  simp only [zvecToFin, finToZvec]
  have hdig : (fun i => (((natToDigits p m x.1 i : ℕ) : ZMod p)).val) = natToDigits p m x.1 := by
    funext i
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (natToDigits_lt p (by omega) m x.1 i)]
  rw [hdig]
  exact digitsToNat_natToDigits p (by omega) m x.1 x.2
/-- Computable equivalence `(Fin m → ZMod p) ≃ Fin (p ^ m)` for `2 ≤ p`. -/
def zvecEquivFin (p m : ℕ) (hp : 2 ≤ p) : (Fin m → ZMod p) ≃ Fin (p ^ m) where
  toFun := zvecToFin p m hp
  invFun := finToZvec p m hp
  left_inv := finToZvec_zvecToFin p m hp
  right_inv := zvecToFin_finToZvec p m hp
theorem zvecToFin_zero (p m : ℕ) (hp : 2 ≤ p) :
    zvecToFin p m hp 0 = ⟨0, Nat.pow_pos (by omega : 0 < p)⟩ := by
  apply Fin.ext
  have : NeZero p := ⟨by omega⟩
  simp [zvecToFin, ZMod.val_zero, digitsToNat_zero]
/-- Construct a permutation of `Fin n` from a pair of inverse tables `f, inv : Fin n → Fin n`
(returning `1` if verification fails). Computable and `O(n)`. -/
def permOfTables (n : ℕ) (f inv : Fin n → Fin n) : Perm (Fin n) :=
  if h : (List.finRange n).all (fun i => decide (inv (f i) = i && f (inv i) = i)) = true then
    { toFun := f
      invFun := inv
      left_inv := fun i => by
        have h1 := List.all_eq_true.1 h i (List.mem_finRange i)
        simp only [decide_eq_true_eq, Bool.and_eq_true] at h1
        exact h1.1
      right_inv := fun i => by
        have h1 := List.all_eq_true.1 h i (List.mem_finRange i)
        simp only [decide_eq_true_eq, Bool.and_eq_true] at h1
        exact h1.2 }
  else 1
theorem permOfTables_apply {n : ℕ} {f inv : Fin n → Fin n}
    (hf : ∀ i, inv (f i) = i) (hi : ∀ i, f (inv i) = i) (i : Fin n) :
    permOfTables n f inv i = f i := by
  have h : (List.finRange n).all (fun j => decide (inv (f j) = j && f (inv j) = j)) = true := by
    rw [List.all_eq_true]
    intro j _
    simp [hf j, hi j]
  unfold permOfTables
  rw [dif_pos h]
  rfl

section ComputabilityChecksB

#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.zvecToFin
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.finToZvec
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.zvecEquivFin
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.permOfTables

end ComputabilityChecksB

/-! ### Section 1c: Computable `NFPoly` degree / remainder and rational-trimming primitives -/
/-- Trim trailing zeros from a `List ℚ`. -/
def qTrim (p : List ℚ) : List ℚ := (p.reverse.dropWhile (· == 0)).reverse
/-- Subtract `q * X^shift * b` from `a` as coefficient lists over `ℚ`. -/
def qSubAt (a b : List ℚ) (shift : ℕ) (q : ℚ) : List ℚ :=
  (List.range (max a.length (b.length + shift))).map fun i =>
    a.getD i 0 - (if shift ≤ i then q * b.getD (i - shift) 0 else 0)
/-- Fuelled Euclidean remainder loop for `qRemMonic`. -/
def qRemMonicGo (d : List ℚ) : ℕ → List ℚ → List ℚ
  | 0, cur => qTrim cur
  | fuel + 1, cur =>
    let c := qTrim cur
    if c.length < d.length then c
    else qRemMonicGo d fuel (qSubAt c d (c.length - d.length) (c.getLastD 0))
/-- Remainder of `p` modulo a monic polynomial `d` (`d.length ≥ 2`), over `ℚ`. -/
def qRemMonic (p d : List ℚ) : List ℚ :=
  let d' := qTrim d
  if d'.length ≤ 1 then [] else qRemMonicGo d' (p.length + 1) (qTrim p)
/-- Exact degree `(h.toK K).natDegree` for valid `K` with `K.μ = μ` (monic irreducible). -/
def nfTrimDeg (μ : ℤ[X]) (h : NFPoly) : ℕ :=
  let d := qTrim ((List.range (μ.natDegree + 1)).map fun k => ((μ.coeff k : ℤ) : ℚ))
  (h.reverse.dropWhile fun c => (qRemMonic c d).isEmpty).reverse.length - 1
/-- Canonical coefficient list of `h : NFPoly` over `ratNF`. -/
def ratTrim (h : NFPoly) : List ℚ := qTrim (h.map fun c => c.headD 0)

section ComputabilityChecksC
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.qTrim
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.qSubAt
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.qRemMonicGo
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.qRemMonic
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.nfTrimDeg
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.ratTrim
end ComputabilityChecksC

/-! ### Section 2: Correctness and polynomial bounds for `mkK0P` -/

section K0Spec
variable {O : GOracle}
theorem mkK0P_valid (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) :
    let K₀ := (mkK0P f a).run O
    K₀.Valid ∧
      K₀.μ = f ∧
      (∃ hpos : 0 < f.natDegree,
        K₀.gen = (ℓ ⟨0, hpos⟩ : ℂ) ∧
        K₀.field = IntermediateField.adjoin ℚ {((ℓ ⟨0, hpos⟩ : (fQ f).rootSet ℂ) : ℂ)}) := by
  classical
  have hm : f.Monic := hg.1
  have hirr : Irreducible f := hg.2.1
  have hirrQ : Irreducible (fQ f) := irreducible_map_rat hm.isPrimitive hirr
  have hsep : (fQ f).Separable := hirrQ.separable
  have hpos : 0 < f.natDegree := by
    have hq := hirrQ.natDegree_pos
    rwa [hm.natDegree_map] at hq
  set c := (labApproxP f a (sepPrec f)).run O
  have hc := labApprox_spec hO hg (sepPrec f)
  have hK₀_eq : (mkK0P f a).run O = ⟨f, c.getD 0 (0, 0), sepPrec f⟩ := by
    simp [mkK0P, Prog.run_bind, c]
  set K₀_nf : NFData := ⟨f, c.getD 0 (0, 0), sepPrec f⟩
  set α₀ : ℂ := (ℓ ⟨0, hpos⟩ : ℂ)
  have hα₀_root : α₀ ∈ (fQ f).rootSet ℂ := (ℓ ⟨0, hpos⟩).2
  have hdist₀ : ‖α₀ - toC (c.getD 0 (0, 0))‖ < (2 : ℝ) ^ (-(sepPrec f : ℤ)) := by
    rw [norm_sub_rev]
    simpa [α₀] using hc.2 ⟨0, hpos⟩
  have hα₀_near : α₀ ∈ K₀_nf.nearRoots := ⟨hα₀_root, hdist₀⟩
  have huniq : ∃! θ, θ ∈ K₀_nf.nearRoots := by
    refine ⟨α₀, hα₀_near, fun β hβ => ?_⟩
    by_contra hne
    have hsep_dist := Core.rootSep hm hsep hα₀_root hβ.1 (Ne.symm hne)
    have htri : ‖α₀ - β‖ ≤ ‖α₀ - toC (c.getD 0 (0, 0))‖ + ‖β - toC (c.getD 0 (0, 0))‖ := by
      have := norm_sub_le (α₀ - toC (c.getD 0 (0, 0))) (β - toC (c.getD 0 (0, 0)))
      simpa [sub_sub_sub_cancel_right] using this
    have h2pow : (2 : ℝ) * (2 : ℝ) ^ (-(sepPrec f : ℤ)) <
        ((2 : ℝ) ^ ((polySize f + 1) * f.natDegree ^ 2))⁻¹ := by
      have heq : sepPrec f = (polySize f + 1) * f.natDegree ^ 2 + 3 := rfl
      rw [heq, zpow_neg, zpow_natCast, pow_add, mul_inv]
      have hpos_r : (0 : ℝ) < ((2 : ℝ) ^ ((polySize f + 1) * f.natDegree ^ 2))⁻¹ := by
        positivity
      norm_num
      linarith
    linarith [hdist₀, hβ.2]
  rw [hK₀_eq]
  have hvalid : K₀_nf.Valid := ⟨hm, hirr, huniq⟩
  have hgen_eq : K₀_nf.gen = α₀ :=
    huniq.unique (K₀_nf.gen_mem_nearRoots hvalid) hα₀_near
  refine ⟨hvalid, rfl, hpos, hgen_eq, ?_⟩
  unfold NFData.field
  rw [hgen_eq]
private theorem polyB_sepPrec : PolyB fun X => (X + 1) * X ^ 2 + 3 :=
  polyB_add (polyB_mul (polyB_add polyB_id (polyB_const 1)) (polyB_pow polyB_id 2)) (polyB_const 3)
theorem mkK0P_size_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ C : ℕ, ∀ f a,
      ((mkK0P f a).run O).size ≤ C * (inSize f a + 2) ^ C ∧
      (mkK0P f a).cost O ≤ C * (inSize f a + 2) ^ C := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨Kl, hKl⟩ := labApprox_cost hO hA
  obtain ⟨KA, hKA⟩ := hA
  let SP : ℕ → ℕ := fun X => (X + 1) * X ^ 2 + 3
  let E' : ℕ → ℕ := fun X => (X + SP X) + matchExp (X + SP X) (X + SP X + 2) + 2
  let W : ℕ → ℕ := fun X => KA * (X + E' X + 2) ^ KA + 12
  let G : ℕ → ℕ := fun X => X + W X + SP X + X * (K₀ * 3 ^ K₀) + Kl * (X + SP X + 2) ^ Kl
  have hSP : PolyB SP := polyB_sepPrec
  have hXS : PolyB fun X => X + SP X := polyB_add polyB_id hSP
  have hE' : PolyB E' := polyB_add (polyB_add hXS (polyB_comp (h := fun Y => matchExp Y (Y + 2))
    (g := fun X => X + SP X) polyB_matchExp hXS)) (polyB_const 2)
  have hW : PolyB W := polyB_add (polyB_mul (polyB_const KA)
    (polyB_pow (polyB_add (polyB_add polyB_id hE') (polyB_const 2)) KA)) (polyB_const 12)
  have hG : PolyB G := polyB_add (polyB_add (polyB_add (polyB_add polyB_id hW) hSP)
    (polyB_mul polyB_id (polyB_const (K₀ * 3 ^ K₀))))
    (polyB_mul (polyB_const Kl) (polyB_pow (polyB_add hXS (polyB_const 2)) Kl))
  obtain ⟨C, hC⟩ := hG
  refine ⟨C, fun f a => ?_⟩
  set X := inSize f a
  have hCX := hC X
  have hps : polySize f ≤ X := by simp [X, inSize]
  have hdeg : f.natDegree ≤ X := (natDegree_le_polySize f).trans hps
  have hP_le : sepPrec f ≤ SP X := by
    simp only [sepPrec, SP]
    have h1 := Nat.mul_le_mul (by omega : polySize f + 1 ≤ X + 1) (Nat.pow_le_pow_left hdeg 2)
    omega
  set P := sepPrec f
  set P' := matchPrec f a P
  have hP' : P' ≤ E' X := by
    have h1 := matchPrec_le f a P
    have hm := matchExp_mono (n := inSize f a + P) (n' := X + SP X)
      (T := inSize f a + P + 2) (T' := X + SP X + 2) (by omega) (by omega)
    simp only [P', E']
    omega
  set c := (labApproxP f a P).run O
  have hcw : ∀ w ∈ c, approxSize w ≤ KA * (X + E' X + 2) ^ KA + 6 := by
    intro w hw
    rcases labApprox_mem hO hw with hw | rfl
    · have h1 : approxSize w ≤ approxListSize (ansRoots O f P') := approxSize_le_of_mem hw
      have h2 := hKA (.approxRoots f P')
      change approxListSize (ansRoots O f P') ≤ KA * (polySize f + P' + 2) ^ KA at h2
      have h3 : KA * (polySize f + P' + 2) ^ KA ≤ KA * (X + E' X + 2) ^ KA :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      omega
    · rw [approxSize_zero]; omega
  have hz0 : approxSize (c.getD 0 (0, 0)) ≤ W X :=
    (approxSize_getD_le hcw 0).trans (by simp only [W]; omega)
  have hrun_sz : ((mkK0P f a).run O).size ≤ C * (X + 2) ^ C := by
    have hr : (mkK0P f a).run O = ⟨f, c.getD 0 (0, 0), P⟩ := by
      simp [mkK0P, Prog.run_bind, c, P]
    rw [hr]
    change polySize f + approxSize (c.getD 0 (0, 0)) + P ≤ C * (X + 2) ^ C
    have hg_le : G X ≤ C * (X + 2) ^ C := hCX
    dsimp only [G] at hg_le
    omega
  have hcost : (mkK0P f a).cost O ≤ C * (X + 2) ^ C := by
    have hst : (stepsP X).cost O ≤ X * (K₀ * 3 ^ K₀) := cost_stepsP hK₀ X
    have hla := hKl f a P
    have hla' : (labApproxP f a P).cost O ≤ Kl * (X + SP X + 2) ^ Kl :=
      hla.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hc_eq : (mkK0P f a).cost O = (stepsP (inSize f a)).cost O + (labApproxP f a P).cost O := by
      simp [mkK0P, Prog.cost_bind, P]
    have hg_le : G X ≤ C * (X + 2) ^ C := hCX
    dsimp only [G] at hg_le
    have hX : inSize f a = X := rfl
    rw [hc_eq, hX]
    omega
  exact ⟨hrun_sz, hcost⟩

end K0Spec

/-! ### Section 3: SLP root approximation specification, separation over `K₀`, and costs -/

section SLPRootsSpec
variable {O : GOracle}
theorem slpVal_relabel_comp {f : ℤ[X]} (ℓ : Labelling f) (P : SLP f.natDegree)
    (π τ : Equiv.Perm (Fin f.natDegree)) :
    slpVal ℓ ((P.relabel π).relabel τ) = slpVal ℓ (P.relabel ⇑(τ * π)) := by
  have hr : ∀ (Q : SLP f.natDegree), (Q.relabel π).relabel τ = Q.relabel ⇑(τ * π) := by
    intro Q
    cases Q with
    | mk gates =>
      dsimp only [SLP.relabel]
      congr 1
      rw [List.map_map]
      refine List.map_congr_left fun g _ => ?_
      cases g <;> simp [SLPGate.relabel, Equiv.Perm.mul_apply]
  rw [hr P]
theorem evalApprox_list_roots_label (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {ℓ : Labelling f} (hg : GoodInput f a ℓ) {K : NFData} {g : NFPoly}
    (E : List (SLP f.natDegree)) (P : ℕ)
    (e : Fin E.length ≃ (g.toK K).rootSet ℂ)
    (he_val : ∀ i : Fin E.length, ((e i : (g.toK K).rootSet ℂ) : ℂ) = slpVal ℓ (E[i.1]'i.2))
    (hsep_E : ∀ i j : Fin E.length, i ≠ j →
      (2 : ℝ) * (2 : ℝ) ^ (-(P : ℤ)) ≤ ‖slpVal ℓ (E[i.1]'i.2) - slpVal ℓ (E[j.1]'j.2)‖) :
    let aE := (approxSLPRootsP f a P E).run O
    ∃ (hlen : aE.length = E.length),
      (∀ i : Fin E.length,
        ‖toC (aE.getD i (0, 0)) - (e i : ℂ)‖ < (2 : ℝ) ^ (-(P : ℤ))) ∧
      LabelledBy (g.toK K) aE ((finCongr hlen).trans e) := by
  classical
  set P_eval := slpRootsEvalPrec f E P
  have hc := labApprox_spec hO hg P_eval
  set c := (labApproxP f a P_eval).run O
  set y : Fin f.natDegree → ℚ × ℚ := fun i => c.getD i (0, 0)
  have hrun : (approxSLPRootsP f a P E).run O = E.map fun Q => Q.evalApprox P_eval y := by
    simp [approxSLPRootsP, Prog.run_bind, P_eval, c, y]
  have hlen : ((approxSLPRootsP f a P E).run O).length = E.length := by
    rw [hrun, List.length_map]
  have hroot : ∀ k : Fin f.natDegree, ‖(ℓ k : ℂ)‖ ≤ 2 ^ polySize f :=
    fun k => norm_root_le hg.1 (ℓ k).2
  have hxy : ∀ k : Fin f.natDegree, ‖toC (y k) - (ℓ k : ℂ)‖ ≤ ((2 : ℝ) ^ P_eval)⁻¹ := by
    intro k
    have hk := (hc.2 k).le
    rwa [zpow_neg, zpow_natCast] at hk
  have herr : ∀ i : Fin E.length,
      ‖toC (((approxSLPRootsP f a P E).run O).getD i (0, 0)) - (e i : ℂ)‖ <
        (2 : ℝ) ^ (-(P : ℤ)) := by
    intro i
    have hget : ((approxSLPRootsP f a P E).run O).getD i (0, 0) =
        (E[i.1]'i.2).evalApprox P_eval y := by
      rw [hrun, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact i.2), List.getElem_map]
    rw [hget, he_val i]
    set Q := E[i.1]'i.2
    have hΔQ : slpΔ Q ≤ (E.map slpΔ).sum :=
      List.le_sum_of_mem (List.mem_map.2 ⟨Q, List.getElem_mem i.2, rfl⟩)
    have hp : slpΔ Q * (polySize f + 4) ≤ P_eval := by
      have h1 : slpΔ Q * (polySize f + 4) ≤ (E.map slpΔ).sum * (polySize f + 4) :=
        Nat.mul_le_mul_right _ hΔQ
      simp only [P_eval, slpRootsEvalPrec]; omega
    have hse : ‖toC (Q.evalApprox P_eval y) - slpVal ℓ Q‖ ≤
        ((2 : ℝ) ^ P_eval)⁻¹ * 2 ^ (slpΔ Q * (polySize f + 4)) :=
      slp_err Q (fun k => (ℓ k : ℂ)) y hroot hxy hp
    have hbound : ((2 : ℝ) ^ P_eval)⁻¹ * 2 ^ (slpΔ Q * (polySize f + 4)) < (2 : ℝ) ^ (-(P : ℤ)) := by
      have hpow1 : (2 : ℝ) ^ (slpΔ Q * (polySize f + 4)) ≤
          2 ^ ((E.map slpΔ).sum * (polySize f + 4)) :=
        pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hΔQ)
      have hpow2 : (2 : ℝ) ^ P_eval =
          2 ^ P * 2 ^ ((E.map slpΔ).sum * (polySize f + 4)) * 2 ^ 3 := by
        simp only [P_eval, slpRootsEvalPrec]
        rw [pow_add, pow_add]
      have hpos1 : (0 : ℝ) < (2 : ℝ) ^ ((E.map slpΔ).sum * (polySize f + 4)) := by positivity
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
      calc ((2 : ℝ) ^ P_eval)⁻¹ * 2 ^ (slpΔ Q * (polySize f + 4))
          ≤ ((2 : ℝ) ^ P_eval)⁻¹ * 2 ^ ((E.map slpΔ).sum * (polySize f + 4)) :=
            mul_le_mul_of_nonneg_left hpow1 (by positivity)
        _ = (2 : ℝ) ^ (-(P : ℤ)) / 8 := by
            rw [hpow2, zpow_neg, zpow_natCast]
            field_simp
            norm_num
        _ < (2 : ℝ) ^ (-(P : ℤ)) := by
            have hposz : (0 : ℝ) < (2 : ℝ) ^ (-(P : ℤ)) := by positivity
            linarith
    exact lt_of_le_of_lt hse hbound
  set aE := (approxSLPRootsP f a P E).run O
  refine ⟨hlen, herr, rfl, fun i j hij => ?_⟩
  let i' : Fin E.length := finCongr hlen i
  let j' : Fin E.length := finCongr hlen j
  have hij' : i' ≠ j' := (finCongr hlen).injective.ne hij
  have hi_err : ‖toC (aE.getD i (0, 0)) - (e i' : ℂ)‖ < (2 : ℝ) ^ (-(P : ℤ)) := by
    simpa [aE, i', finCongr] using herr i'
  have hsep_ij := hsep_E i' j' hij'
  have he_i : (((((finCongr hlen).trans e) i) : (g.toK K).rootSet ℂ) : ℂ) = (e i' : ℂ) := rfl
  have he_j : (((((finCongr hlen).trans e) j) : (g.toK K).rootSet ℂ) : ℂ) = (e j' : ℂ) := rfl
  change ‖toC (aE.getD i (0, 0)) - (((((finCongr hlen).trans e) i) : (g.toK K).rootSet ℂ) : ℂ)‖ <
    ‖toC (aE.getD i (0, 0)) - (((((finCongr hlen).trans e) j) : (g.toK K).rootSet ℂ) : ℂ)‖
  rw [he_i, he_j]
  have htri : ‖(e i' : ℂ) - (e j' : ℂ)‖ ≤
      ‖toC (aE.getD i (0, 0)) - (e i' : ℂ)‖ + ‖toC (aE.getD i (0, 0)) - (e j' : ℂ)‖ := by
    calc ‖(e i' : ℂ) - (e j' : ℂ)‖
        = ‖(toC (aE.getD i (0, 0)) - (e j' : ℂ)) - (toC (aE.getD i (0, 0)) - (e i' : ℂ))‖ := by
          ring_nf
      _ ≤ ‖toC (aE.getD i (0, 0)) - (e j' : ℂ)‖ + ‖toC (aE.getD i (0, 0)) - (e i' : ℂ)‖ :=
          norm_sub_le _ _
      _ = ‖toC (aE.getD i (0, 0)) - (e i' : ℂ)‖ + ‖toC (aE.getD i (0, 0)) - (e j' : ℂ)‖ :=
          add_comm _ _
  rw [← he_val i', ← he_val j'] at hsep_ij
  linarith

theorem symPolyNF_roots_conjClosed {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {K : NFData} {conjPairs : List (SLP f.natDegree × List (SLP f.natDegree))}
    (hspec : SymPolyNFSpec f a ℓ K conjPairs) :
    ConjClosed (((conjPairs.flatMap Prod.snd).map (slpVal ℓ)).toFinset) := by
  classical
  obtain ⟨hg, hK, hlen, p0, _, _, hgen, hstab, _, hinj, hroots, hconj⟩ := hspec
  have hm := hg.1
  have hirr := hg.2.1
  have hsep_f : (fQ f).Separable := (irreducible_map_rat hm.isPrimitive hirr).separable
  have hKmon := hK.1
  have hKirr := hK.2.1
  set R_all : Finset ℂ := ((conjPairs.flatMap Prod.snd).map (slpVal ℓ)).toFinset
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
  have hR_L : ∀ e ∈ R_all, e ∈ L := fun e he => by
    rw [List.mem_toFinset, List.mem_map] at he
    obtain ⟨Q, _, rfl⟩ := he
    rw [← hvL Q]
    exact (vL Q).2
  rw [conjClosed_iff_galStable L hR_L]
  intro σ x hx
  have hx' : (x : ℂ) ∈ R_all := hx
  rw [List.mem_toFinset, List.mem_map] at hx'
  obtain ⟨Q, hQ_mem, hQx⟩ := hx'
  rw [List.mem_flatMap] at hQ_mem
  obtain ⟨p, hp_mem, hQp⟩ := hQ_mem
  obtain ⟨π, hπ_gal, hπ_gen, hπ_list⟩ := hconj p hp_mem
  have hmem_ms : slpVal ℓ Q ∈ (p.2.map (slpVal ℓ) : Multiset ℂ) :=
    Multiset.mem_coe.2 (List.mem_map.2 ⟨Q, hQp, rfl⟩)
  rw [hπ_list, Multiset.mem_coe, List.mem_map] at hmem_ms
  obtain ⟨Q₀, hQ₀_mem, hQ₀_val⟩ := hmem_ms
  have hx_eq : x = vL (Q₀.relabel π) := Subtype.ext (by rw [hvL, hQ₀_val, hQx])
  set τ := permOfAut (fQ f) ℂ ℓ σ
  have hτ_gal : τ ∈ GalLab f ℓ := permOfAut_mem (fQ f) ℂ ℓ σ
  have hτπ_gal : τ * π ∈ GalLab f ℓ := Subgroup.mul_mem _ hτ_gal hπ_gal
  have hσx_val : ((σ x : L) : ℂ) = slpVal ℓ (Q₀.relabel ⇑(τ * π)) := by
    rw [hx_eq, hφ_vL σ (Q₀.relabel π), slpVal_relabel_comp]
  have hp1_root : slpVal ℓ (p0.1.relabel ⇑(τ * π)) ∈ (fQ K.μ).rootSet ℂ := by
    have hp_root : slpVal ℓ p.1 ∈ (fQ K.μ).rootSet ℂ := hroots p hp_mem
    have hvl_root : (vL (p0.1.relabel π) : ℂ) ∈ (fQ K.μ).rootSet ℂ := by
      rw [hvL, hπ_gen]; exact hp_root
    have hσ_root : (σ (vL (p0.1.relabel π)) : ℂ) ∈ (fQ K.μ).rootSet ℂ := by
      rw [mem_rootSet_of_ne (fQ_ne_zero hKmon.ne_zero)]
      have h1 : aeval (vL (p0.1.relabel π) : ℂ) (fQ K.μ) = 0 :=
        (mem_rootSet_of_ne (fQ_ne_zero hKmon.ne_zero)).1 hvl_root
      have h2 : aeval (vL (p0.1.relabel π)) (fQ K.μ) = 0 := by
        apply Subtype.val_injective
        change (L.val (aeval (vL (p0.1.relabel π)) (fQ K.μ)) : ℂ) = 0
        rw [← Polynomial.aeval_algHom_apply L.val]
        exact h1
      have h3 : aeval (σ (vL (p0.1.relabel π))) (fQ K.μ) = 0 := by
        change aeval ((σ : L →ₐ[ℚ] L) (vL (p0.1.relabel π))) (fQ K.μ) = 0
        rw [Polynomial.aeval_algHom_apply, h2, map_zero]
      change aeval (L.val (σ (vL (p0.1.relabel π)))) (fQ K.μ) = 0
      rw [Polynomial.aeval_algHom_apply, h3, map_zero]
    rwa [hφ_vL σ (p0.1.relabel π), slpVal_relabel_comp] at hσ_root
  have hall_roots : ∃ p' ∈ conjPairs, slpVal ℓ p'.1 = slpVal ℓ (p0.1.relabel ⇑(τ * π)) := by
    set S_p : Finset ℂ := (conjPairs.map fun q => slpVal ℓ q.1).toFinset
    set R_K : Finset ℂ := ((fQ K.μ).aroots ℂ).toFinset
    have hS_sub : S_p ⊆ R_K := by
      intro z hz
      rw [List.mem_toFinset, List.mem_map] at hz
      obtain ⟨q, hq, rfl⟩ := hz
      have hqr := (mem_rootSet_of_ne (fQ_ne_zero hKmon.ne_zero)).1 (hroots q hq)
      rw [Multiset.mem_toFinset, mem_aroots]
      exact ⟨fQ_ne_zero hKmon.ne_zero, hqr⟩
    have hS_card : S_p.card = K.μ.natDegree := by
      rw [List.toFinset_card_of_nodup hinj, List.length_map, hlen]
    have hRK_card : R_K.card ≤ K.μ.natDegree := by
      calc R_K.card ≤ ((fQ K.μ).aroots ℂ).card := Multiset.toFinset_card_le _
        _ ≤ ((fQ K.μ).map (algebraMap ℚ ℂ)).natDegree := Polynomial.card_roots' _
        _ ≤ (fQ K.μ).natDegree := Polynomial.natDegree_map_le
        _ = K.μ.natDegree := natDegree_fQ
    have hS_eq : S_p = R_K := Finset.eq_of_subset_of_card_le hS_sub (by omega)
    have hmem_RK : slpVal ℓ (p0.1.relabel ⇑(τ * π)) ∈ R_K := by
      rw [Multiset.mem_toFinset, mem_aroots]
      exact ⟨fQ_ne_zero hKmon.ne_zero,
        (mem_rootSet_of_ne (fQ_ne_zero hKmon.ne_zero)).1 hp1_root⟩
    rw [← hS_eq, List.mem_toFinset, List.mem_map] at hmem_RK
    exact hmem_RK
  obtain ⟨p', hp'_mem, hp'_eq⟩ := hall_roots
  obtain ⟨π', hπ'_gal, hπ'_gen, hπ'_list⟩ := hconj p' hp'_mem
  obtain ⟨φ', hφ'⟩ := (mem_galPermGroup_iff_adjoin (fQ f) ℂ ℓ π').1 hπ'_gal
  have hπ'_perm : permOfAut (fQ f) ℂ ℓ φ' = π' := by
    refine Equiv.ext fun i => ?_
    apply ℓ.injective
    apply Subtype.val_injective
    rw [coe_permOfAut, hφ' i]
  have hπ'inv_perm : permOfAut (fQ f) ℂ ℓ φ'.symm = π'⁻¹ := by
    refine Equiv.ext fun i => ?_
    apply ℓ.injective
    apply Subtype.val_injective
    rw [coe_permOfAut]
    have h1 := hφ' (π'⁻¹ i)
    rw [perm_apply_inv_self] at h1
    have h2 : φ'.symm ⟨(ℓ i : ℂ), mem_rootField _ ℂ (ℓ i).2⟩ =
        ⟨(ℓ (π'⁻¹ i) : ℂ), mem_rootField _ ℂ (ℓ (π'⁻¹ i)).2⟩ := by
      apply φ'.injective
      apply Subtype.val_injective
      simpa using h1.symm
    simpa using congrArg Subtype.val h2
  have hdiff_gal : π'⁻¹ * (τ * π) ∈ GalLab f ℓ :=
    Subgroup.mul_mem _ (Subgroup.inv_mem _ hπ'_gal) hτπ_gal
  have hfix_p01 : slpVal ℓ (p0.1.relabel ⇑(π'⁻¹ * (τ * π))) = K.gen := by
    rw [← slpVal_relabel_comp, ← hπ'inv_perm, ← hφ_vL φ'.symm]
    have hveq : vL (p0.1.relabel ⇑(τ * π)) = φ' (vL p0.1) := by
      apply Subtype.val_injective
      rw [hvL, hφ_vL φ' p0.1, hπ'_perm, hπ'_gen, hp'_eq]
    rw [hveq, AlgEquiv.symm_apply_apply, hvL, hgen]
  have hms := hstab (π'⁻¹ * (τ * π)) hdiff_gal hfix_p01
  have hQ₀_mem_ms : slpVal ℓ (Q₀.relabel ⇑(π'⁻¹ * (τ * π))) ∈
      (p0.2.map (slpVal ℓ) : Multiset ℂ) := by
    rw [← hms, Multiset.mem_coe, List.mem_map]
    exact ⟨Q₀, hQ₀_mem, rfl⟩
  rw [Multiset.mem_coe, List.mem_map] at hQ₀_mem_ms
  obtain ⟨Q₁, hQ₁_mem, hQ₁_eq⟩ := hQ₀_mem_ms
  have hval_final : ((σ x : L) : ℂ) = slpVal ℓ (Q₁.relabel π') := by
    rw [hσx_val, ← hπ'_perm, ← hφ_vL φ' Q₁]
    have hsub : φ' (vL Q₁) = φ' (vL (Q₀.relabel ⇑(π'⁻¹ * (τ * π)))) := by
      congr 1
      apply Subtype.val_injective
      rw [hvL, hvL, hQ₁_eq]
    rw [hsub, hφ_vL φ', slpVal_relabel_comp, hπ'_perm, mul_inv_cancel_left]
  have hmem_p' : slpVal ℓ (Q₁.relabel π') ∈ (p'.2.map (slpVal ℓ) : Multiset ℂ) := by
    rw [hπ'_list, Multiset.mem_coe, List.mem_map]
    exact ⟨Q₁, hQ₁_mem, rfl⟩
  rw [Multiset.mem_coe, List.mem_map] at hmem_p'
  obtain ⟨Q₂, hQ₂_mem, hQ₂_eq⟩ := hmem_p'
  change ((σ x : L) : ℂ) ∈ R_all
  rw [hval_final, ← hQ₂_eq, List.mem_toFinset, List.mem_map]
  exact ⟨Q₂, List.mem_flatMap.2 ⟨p', hp'_mem, hQ₂_mem⟩, rfl⟩

theorem evalApprox_symPolyNF_roots_label (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {ℓ : Labelling f} {K : NFData}
    {conjPairs : List (SLP f.natDegree × List (SLP f.natDegree))}
    (hspec : SymPolyNFSpec f a ℓ K conjPairs)
    (hsep : (((symPolyNFP f a K conjPairs).run O).toK K).Separable) :
    let H := (symPolyNFP f a K conjPairs).run O
    let E₀ := (conjPairs.head?.map Prod.snd).getD []
    let P := symSepPrec f conjPairs
    let aE := (approxSLPRootsP f a P E₀).run O
    ∃ (hlen : aE.length = E₀.length)
      (e : Fin E₀.length ≃ (H.toK K).rootSet ℂ),
      (∀ i : Fin E₀.length, ((e i : (H.toK K).rootSet ℂ) : ℂ) = slpVal ℓ (E₀[i.1]'i.2)) ∧
      (∀ i : Fin E₀.length,
        ‖toC (aE.getD i (0, 0)) - (e i : ℂ)‖ < (2 : ℝ) ^ (-(P : ℤ))) ∧
      LabelledBy (H.toK K) aE ((finCongr hlen).trans e) := by
  classical
  set H := (symPolyNFP f a K conjPairs).run O
  set E₀ := (conjPairs.head?.map Prod.snd).getD []
  set P := symSepPrec f conjPairs
  obtain ⟨hHmon, hHC⟩ := symPolyNF_spec hO hspec
  have hg := hspec.1
  have hm := hg.1
  have hHC_eq : (H.toK K).map (algebraMap K.field ℂ) =
      (E₀.map fun Q => X - C (slpVal ℓ Q)).prod := by
    rw [NFPoly.map_toK]
    exact hHC
  have hHC_sep : ((H.toK K).map (algebraMap K.field ℂ)).Separable := hsep.map
  have hroots_nodup : ((E₀.map (slpVal ℓ) : List ℂ)).Nodup := by
    have h1 : (E₀.map fun Q => X - C (slpVal ℓ Q)).prod =
        ((E₀.map (slpVal ℓ)).map fun z : ℂ => X - C z).prod := by
      rw [List.map_map]; rfl
    rw [h1] at hHC_eq
    have hms : ((H.toK K).map (algebraMap K.field ℂ)).roots = (E₀.map (slpVal ℓ) : Multiset ℂ) := by
      rw [hHC_eq]
      have hprod : ((E₀.map (slpVal ℓ)).map fun z : ℂ => X - C z).prod =
          ((E₀.map (slpVal ℓ) : Multiset ℂ).map fun z => X - C z).prod := by
        rw [Multiset.map_coe, Multiset.prod_coe]
      rw [hprod, roots_multiset_prod_X_sub_C]
    have hnd := nodup_roots hHC_sep
    rw [hms] at hnd
    exact Multiset.coe_nodup.1 hnd
  have hinj_E : Function.Injective (fun i : Fin E₀.length => slpVal ℓ (E₀[i.1]'i.2)) := by
    intro i j hij
    have hi : i.1 < (E₀.map (slpVal ℓ)).length := by simp [i.2]
    have hj : j.1 < (E₀.map (slpVal ℓ)).length := by simp [j.2]
    have hget : (E₀.map (slpVal ℓ))[i.1]'hi = (E₀.map (slpVal ℓ))[j.1]'hj := by
      simpa using hij
    have hinj_list := (List.nodup_iff_injective_getElem.1 hroots_nodup) (a₁ := ⟨i.1, hi⟩) (a₂ := ⟨j.1, hj⟩) hget
    exact Fin.ext (Fin.mk.inj hinj_list)
  have hroot_mem : ∀ i : Fin E₀.length, slpVal ℓ (E₀[i.1]'i.2) ∈ (H.toK K).rootSet ℂ := by
    intro i
    have hne : H.toK K ≠ 0 := hHmon.ne_zero
    rw [mem_rootSet_of_ne hne, Polynomial.aeval_def, ← Polynomial.eval_map, hHC_eq, eval_list_prod,
      List.map_map]
    apply List.prod_eq_zero
    rw [List.mem_map]
    exact ⟨E₀[i.1]'i.2, List.getElem_mem i.2, by simp⟩
  let f_sub : Fin E₀.length → (H.toK K).rootSet ℂ :=
    fun i => ⟨slpVal ℓ (E₀[i.1]'i.2), hroot_mem i⟩
  have hf_inj : Function.Injective f_sub := fun i j h => hinj_E (congrArg Subtype.val h)
  have hf_surj : Function.Surjective f_sub := by
    rintro ⟨z, hz⟩
    have hne : H.toK K ≠ 0 := hHmon.ne_zero
    have hze : ((H.toK K).map (algebraMap K.field ℂ)).eval z = 0 := by
      have h1 := (mem_rootSet_of_ne hne).1 hz
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using h1
    rw [hHC_eq, eval_list_prod, List.map_map, List.prod_eq_zero_iff, List.mem_map] at hze
    obtain ⟨Q, hQ, hQz⟩ := hze
    simp only [Function.comp_apply, eval_sub, eval_X, eval_C, sub_eq_zero] at hQz
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hQ
    exact ⟨⟨k, hk⟩, Subtype.ext hQz.symm⟩
  let e : Fin E₀.length ≃ (H.toK K).rootSet ℂ := Equiv.ofBijective f_sub ⟨hf_inj, hf_surj⟩
  have he_val : ∀ i : Fin E₀.length, ((e i : (H.toK K).rootSet ℂ) : ℂ) = slpVal ℓ (E₀[i.1]'i.2) :=
    fun _ => rfl
  set R_all : Finset ℂ := ((conjPairs.flatMap Prod.snd).map (slpVal ℓ)).toFinset
  have hR_cc : ConjClosed R_all := symPolyNF_roots_conjClosed hspec
  have hR_int : ∀ x ∈ R_all, IsIntegral ℤ x := by
    intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨Q, _, rfl⟩ := hx
    exact slpVal_isIntegral hm ℓ Q
  set Δ := conjDelta conjPairs
  set M := (conjPairs.map fun p => p.2.length).sum
  set B : ℝ := 2 ^ (Δ * (polySize f + 2))
  have hB1 : (1 : ℝ) ≤ B := one_le_pow₀ (by norm_num)
  have hR_bnd : ∀ x ∈ R_all, ‖x‖ ≤ B := by
    intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨Q, hQ, rfl⟩ := hx
    rw [List.mem_flatMap] at hQ
    obtain ⟨p, hp, hQp⟩ := hQ
    have hΔQ : slpΔ Q ≤ Δ := by
      have h1 : slpΔ Q ≤ (p.2.map slpΔ).sum :=
        List.le_sum_of_mem (List.mem_map.2 ⟨Q, hQp, rfl⟩)
      have h2 := slpΔ_le_conjDelta hp
      omega
    have hroot : ∀ k, ‖(ℓ k : ℂ)‖ ≤ 2 ^ polySize f := fun k => norm_root_le hm (ℓ k).2
    have hval := slp_val_le Q (fun k => (ℓ k : ℂ)) hroot
    change ‖Q.eval (fun k => (ℓ k : ℂ))‖ ≤ B
    refine hval.trans ?_
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hΔQ)
  have hR_card : R_all.card ≤ M := by
    calc R_all.card ≤ ((conjPairs.flatMap Prod.snd).map (slpVal ℓ)).length := List.toFinset_card_le _
      _ = (conjPairs.flatMap Prod.snd).length := List.length_map _
      _ = M := by simp [M, List.length_flatMap]
  have hE₀_sub : ∀ i : Fin E₀.length, slpVal ℓ (E₀[i.1]'i.2) ∈ R_all := by
    intro i
    obtain ⟨p0, hp0_mem, hhead, _⟩ := hspec.2.2.2
    have hE₀_eq : E₀ = p0.2 := by simp [E₀, hhead]
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨E₀[i.1]'i.2, List.mem_flatMap.2 ⟨p0, hp0_mem, ?_⟩, rfl⟩
    rw [← hE₀_eq]
    exact List.getElem_mem i.2
  have hsep_E : ∀ i j : Fin E₀.length, i ≠ j →
      (2 : ℝ) * (2 : ℝ) ^ (-(P : ℤ)) ≤ ‖slpVal ℓ (E₀[i.1]'i.2) - slpVal ℓ (E₀[j.1]'j.2)‖ := by
    intro i j hij
    have hne : slpVal ℓ (E₀[i.1]'i.2) ≠ slpVal ℓ (E₀[j.1]'j.2) := fun h => hij (hinj_E h)
    have hsep_s := separation_of_card_le hR_cc hR_int hB1 hR_bnd hR_card
      (hE₀_sub i) (hE₀_sub j) hne
    have h2B : (2 * B) ^ (M ^ 2) = (2 : ℝ) ^ ((Δ * (polySize f + 2) + 1) * M ^ 2) := by
      have hB' : 2 * B = (2 : ℝ) ^ (Δ * (polySize f + 2) + 1) := by
        simp [B, pow_succ']
      rw [hB', ← pow_mul]
    have hpow_le : (2 : ℝ) * (2 : ℝ) ^ (-(P : ℤ)) ≤ ((2 * B) ^ (M ^ 2))⁻¹ := by
      rw [h2B, zpow_neg, zpow_natCast]
      have hPe : P = (Δ * (polySize f + 2) + 1) * M ^ 2 + 2 := rfl
      rw [hPe, pow_add, mul_inv]
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ ((Δ * (polySize f + 2) + 1) * M ^ 2))⁻¹ := by positivity
      norm_num
      linarith
    exact hpow_le.trans hsep_s
  obtain ⟨hlen, herr, hlab⟩ := evalApprox_list_roots_label hO hg E₀ P e he_val hsep_E
  exact ⟨hlen, e, he_val, herr, hlab⟩

theorem approxSLPRootsP_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ C : ℕ, ∀ f a P (E : List (SLP f.natDegree)),
      approxListSize ((approxSLPRootsP f a P E).run O) ≤
        C * (f.natDegree + inSize f a + E.length + (E.map slpMeasure).sum + P + 2) ^ C ∧
      (approxSLPRootsP f a P E).cost O ≤
        C * (f.natDegree + inSize f a + E.length + (E.map slpMeasure).sum + P + 2) ^ C := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨Kl, hKl⟩ := labApprox_cost hO hA
  obtain ⟨KA, hKA⟩ := hA
  let ΔB : ℕ → ℕ := fun X => X * ((X + 1) ^ 2 * (X + 1) + 1)
  let PE : ℕ → ℕ := fun X => X + ΔB X * (X + 4) + 3
  let MP : ℕ → ℕ := fun X => (X + PE X) + matchExp (X + PE X) (X + PE X + 2) + 2
  let W : ℕ → ℕ := fun X => KA * (X + MP X + 2) ^ KA + 12
  let M_sz : ℕ → ℕ := fun X => (X + W X + 2) * X
  let OutB : ℕ → ℕ := fun X => X * (2 * (2 * M_sz X + 2 * PE X + 4) + 12) + 1
  let G : ℕ → ℕ := fun X =>
    OutB X + (X + 1) * (K₀ * 3 ^ K₀) + Kl * (X + PE X + 2) ^ Kl +
    (X * (X + 1) + X) * (K₀ * 3 ^ K₀)
  have hΔB : PolyB ΔB := polyB_mul polyB_id (polyB_add (polyB_mul (polyB_pow (polyB_add polyB_id
    (polyB_const 1)) 2) (polyB_add polyB_id (polyB_const 1))) (polyB_const 1))
  have hPE : PolyB PE := polyB_add (polyB_add polyB_id (polyB_mul hΔB
    (polyB_add polyB_id (polyB_const 4)))) (polyB_const 3)
  have hXP : PolyB fun X => X + PE X := polyB_add polyB_id hPE
  have hMP : PolyB MP := polyB_add (polyB_add hXP (polyB_comp (h := fun Y => matchExp Y (Y + 2))
    (g := fun X => X + PE X) polyB_matchExp hXP)) (polyB_const 2)
  have hW : PolyB W := polyB_add (polyB_mul (polyB_const KA)
    (polyB_pow (polyB_add (polyB_add polyB_id hMP) (polyB_const 2)) KA)) (polyB_const 12)
  have hM : PolyB M_sz := polyB_mul (polyB_add (polyB_add polyB_id hW) (polyB_const 2)) polyB_id
  have hOutB : PolyB OutB := polyB_add (polyB_mul polyB_id (polyB_add (polyB_mul (polyB_const 2)
    (polyB_add (polyB_add (polyB_mul (polyB_const 2) hM) (polyB_mul (polyB_const 2) hPE))
      (polyB_const 4))) (polyB_const 12))) (polyB_const 1)
  have hG : PolyB G := polyB_add (polyB_add (polyB_add hOutB
    (polyB_mul (polyB_add polyB_id (polyB_const 1)) (polyB_const (K₀ * 3 ^ K₀))))
    (polyB_mul (polyB_const Kl) (polyB_pow (polyB_add hXP (polyB_const 2)) Kl)))
    (polyB_mul (polyB_add (polyB_mul polyB_id (polyB_add polyB_id (polyB_const 1))) polyB_id)
      (polyB_const (K₀ * 3 ^ K₀)))
  obtain ⟨C, hC⟩ := hG
  refine ⟨C, fun f a P E => ?_⟩
  set X := f.natDegree + inSize f a + E.length + (E.map slpMeasure).sum + P
  have hCX := hC X
  have hin : inSize f a ≤ X := by omega
  have hps : polySize f ≤ X := by unfold inSize at hin; omega
  have halen : a.length ≤ X := (length_le_approxListSize a).trans (by unfold inSize at hin; omega)
  have hElen : E.length ≤ X := by omega
  have hEsum : (E.map slpMeasure).sum ≤ X := by omega
  have hΔsum : (E.map slpΔ).sum ≤ ΔB X := sum_slpΔ_le E hElen hEsum
  set P_eval := slpRootsEvalPrec f E P
  have hP_le : P_eval ≤ PE X := by
    have hmul : (E.map slpΔ).sum * (polySize f + 4) ≤ ΔB X * (X + 4) :=
      Nat.mul_le_mul hΔsum (by omega)
    simp only [P_eval, slpRootsEvalPrec, PE]; omega
  set c := (labApproxP f a P_eval).run O
  have hclen : c.length = a.length := by
    dsimp only [c]
    rw [run_labApproxP hO, List.length_map]
  have hclenX : c.length ≤ X := hclen ▸ halen
  set P' := matchPrec f a P_eval
  have hP' : P' ≤ MP X := by
    have h1 := matchPrec_le f a P_eval
    have hm := matchExp_mono (n := inSize f a + P_eval) (n' := X + PE X)
      (T := inSize f a + P_eval + 2) (T' := X + PE X + 2) (by omega) (by omega)
    simp only [P', MP]; omega
  have hcw : ∀ w ∈ c, approxSize w ≤ KA * (X + MP X + 2) ^ KA + 6 := by
    intro w hw
    rcases labApprox_mem hO hw with hw | rfl
    · have h1 : approxSize w ≤ approxListSize (ansRoots O f P') := approxSize_le_of_mem hw
      have h2 := hKA (.approxRoots f P')
      change approxListSize (ansRoots O f P') ≤ KA * (polySize f + P' + 2) ^ KA at h2
      have h3 : KA * (polySize f + P' + 2) ^ KA ≤ KA * (X + MP X + 2) ^ KA :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      omega
    · rw [approxSize_zero]; omega
  let y : Fin f.natDegree → ℚ × ℚ := fun i => c.getD i (0, 0)
  have hy_sz : ∀ i, approxSize (y i) ≤ W X :=
    fun i => (approxSize_getD_le hcw i.1).trans (by simp only [W]; omega)
  have hQ_sz : ∀ Q ∈ E, approxSize (Q.evalApprox P_eval y) ≤
      2 * (2 * M_sz X + 2 * PE X + 4) + 12 := by
    intro Q hQ
    have hQm : slpMeasure Q ≤ X := (List.le_sum_of_mem (List.mem_map_of_mem hQ)).trans hEsum
    have hQs : Q.size ≤ X := by unfold slpMeasure at hQm; omega
    have hQd : Q.deg ≤ X := by unfold slpMeasure at hQm; omega
    have hcs := cSmall_evalApprox Q P_eval y (W := W X) (S := X) (d := X) hy_sz hQs hQd
    have hD0 : 0 < 2 ^ P_eval := by positivity
    have hDd : 2 ^ P_eval ≤ 2 ^ PE X := Nat.pow_le_pow_right (by norm_num) hP_le
    have hr1 := ratSize_le_of_small hD0 hDd hcs.1
    have hr2 := ratSize_le_of_small hD0 hDd hcs.2
    have hmsz : (X + W X + 2) * X = M_sz X := rfl
    rw [hmsz] at hr1 hr2
    change ratSize (Q.evalApprox P_eval y).1 + ratSize (Q.evalApprox P_eval y).2 ≤ _
    omega
  have hrun : (approxSLPRootsP f a P E).run O = E.map fun Q => Q.evalApprox P_eval y := by
    simp [approxSLPRootsP, Prog.run_bind, P_eval, c, y]
  have hout : approxListSize ((approxSLPRootsP f a P E).run O) ≤ C * (X + 2) ^ C := by
    rw [hrun]
    unfold approxListSize
    have hsum := List.sum_le_length_nsmul
      ((E.map fun Q => Q.evalApprox P_eval y).map approxSize)
      (2 * (2 * M_sz X + 2 * PE X + 4) + 12) fun s hs => by
        rw [List.mem_map] at hs
        obtain ⟨z, hz, rfl⟩ := hs
        rw [List.mem_map] at hz
        obtain ⟨Q, hQ, rfl⟩ := hz
        exact hQ_sz Q hQ
    rw [List.length_map, List.length_map, smul_eq_mul] at hsum
    have hmul : E.length * (2 * (2 * M_sz X + 2 * PE X + 4) + 12) ≤
        X * (2 * (2 * M_sz X + 2 * PE X + 4) + 12) := Nat.mul_le_mul_right _ hElen
    dsimp only [OutB, G] at hCX ⊢
    omega
  have hEsize_sum : (E.map SLP.size).sum ≤ X := by
    have h1 : ∀ Q ∈ E, Q.size ≤ slpMeasure Q := fun Q _ => by unfold slpMeasure; omega
    have h2 : (E.map SLP.size).sum ≤ (E.map slpMeasure).sum := by
      clear * - h1
      induction E with
      | nil => simp
      | cons Q E ih =>
        simp only [List.map_cons, List.sum_cons]
        have := h1 Q List.mem_cons_self
        have := ih fun Q' hQ' => h1 Q' (List.mem_cons_of_mem _ hQ')
        omega
    exact h2.trans hEsum
  have hcost : (approxSLPRootsP f a P E).cost O ≤ C * (X + 2) ^ C := by
    have hst1 := cost_stepsP hK₀ (f.natDegree + inSize f a + E.length + (E.map slpMeasure).sum + P + 1)
    have hst1' : (stepsP (f.natDegree + inSize f a + E.length + (E.map slpMeasure).sum + P + 1)).cost O ≤
        (X + 1) * (K₀ * 3 ^ K₀) :=
      hst1.trans (Nat.mul_le_mul_right _ (by omega))
    have hla : (labApproxP f a P_eval).cost O ≤ Kl * (X + PE X + 2) ^ Kl :=
      (hKl f a P_eval).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold inSize at hin; omega) _))
    have hst2 := cost_stepsP hK₀ ((E.map SLP.size).sum * (c.length + 1) + E.length)
    have hmul_sz : (E.map SLP.size).sum * (c.length + 1) + E.length ≤ X * (X + 1) + X := by
      have := Nat.mul_le_mul hEsize_sum (by omega : c.length + 1 ≤ X + 1)
      omega
    have hst2' : (stepsP ((E.map SLP.size).sum * (c.length + 1) + E.length)).cost O ≤
        (X * (X + 1) + X) * (K₀ * 3 ^ K₀) :=
      hst2.trans (Nat.mul_le_mul_right _ hmul_sz)
    simp only [approxSLPRootsP, Prog.cost_bind, Prog.cost_pure', add_zero]
    change (stepsP (f.natDegree + inSize f a + E.length + (E.map slpMeasure).sum + P + 1)).cost O +
      ((labApproxP f a P_eval).cost O +
        ((stepsP ((E.map SLP.size).sum * (c.length + 1) + E.length)).cost O + 0)) ≤ C * (X + 2) ^ C
    dsimp only [G] at hCX ⊢
    omega
  exact ⟨hout, hcost⟩

end SLPRootsSpec

/-! ### Section 4: Deterministic 3-parameter Vandermonde curve (`M2_TheoremB4_PA_HA.md` §6.1(2)) -/

section Vandermonde3Param

theorem exists_nat_le_eval_ne_zero {P : ℂ[X]} {D : ℕ} (hP : P ≠ 0) (hD : P.natDegree ≤ D) :
    ∃ k : ℕ, k ≤ D ∧ P.eval (k : ℂ) ≠ 0 := by
  by_contra h
  push Not at h
  set S : Finset ℂ := (Finset.range (D + 1)).image (fun k : ℕ => (k : ℂ))
  have hS_sub : S ⊆ P.roots.toFinset := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨k, hk, rfl⟩ := hz
    rw [Finset.mem_range] at hk
    rw [Multiset.mem_toFinset, mem_roots hP, IsRoot.def]
    exact h k (by omega)
  have hS_card : S.card = D + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hcard_le : S.card ≤ P.natDegree :=
    (Finset.card_le_card hS_sub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
  omega

/-- Polynomial version of the 3-parameter Vandermonde curve hitting theorem. -/
theorem F_theta_vandermonde_3param_poly {R N M m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    (p q : Fin R → Fin N → ℂ[X])
    (hp_ne : ∀ r i, p r i ≠ 0)
    (hp_deg : ∀ r i, (p r i).natDegree ≤ M)
    (hq_ne : ∀ r j, q r j ≠ 0)
    (hq_deg : ∀ r j, (q r j).natDegree ≤ M)
    (hnonprop : ∀ (r : Fin R) (j : Fin N), ¬ ∃ c : ℂ, p r ⟨0, hN⟩ = C c * q r j) :
    ∃ u w t : ℕ,
      u ≤ R * N * M ∧ w ≤ R * N * M ∧ t ≤ R * (m + 1) * N ∧
      ∀ r : Fin R,
        (∏ i : Fin N, ((p r i).eval (u : ℂ) + (t : ℂ) * (p r i).eval (w : ℂ))) ≠ 0 ∧
        (∏ i : Fin N, ((p r i).eval (u : ℂ) + (t : ℂ) * (p r i).eval (w : ℂ))) ^ m ≠
          (∏ j : Fin N, ((q r j).eval (u : ℂ) + (t : ℂ) * (q r j).eval (w : ℂ))) ^ m := by
  classical
  let Pw : ℂ[X] := ∏ r : Fin R, ∏ i : Fin N, p r i
  have hPw_ne : Pw ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun r _ => Finset.prod_ne_zero_iff.2 fun i _ => hp_ne r i
  have hPw_deg : Pw.natDegree ≤ R * N * M := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ _r : Fin R, (∏ i : Fin N, p _r i).natDegree
        ≤ ∑ _r : Fin R, N * M := by
          refine Finset.sum_le_sum fun r _ => (Polynomial.natDegree_prod_le _ _).trans ?_
          calc ∑ _i : Fin N, (p r _i).natDegree ≤ ∑ _i : Fin N, M :=
                Finset.sum_le_sum fun i _ => hp_deg r i
            _ = N * M := by simp
      _ = R * N * M := by simp [mul_assoc]
  obtain ⟨w, hw_le, hw_eval⟩ := exists_nat_le_eval_ne_zero hPw_ne hPw_deg
  have hpw_ne : ∀ r i, (p r i).eval (w : ℂ) ≠ 0 := by
    intro r i h0
    apply hw_eval
    simp only [Pw, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  let D : Fin R → Fin N → ℂ[X] := fun r j =>
    C ((p r ⟨0, hN⟩).eval (w : ℂ)) * q r j - C ((q r j).eval (w : ℂ)) * p r ⟨0, hN⟩
  have hD_ne : ∀ r j, D r j ≠ 0 := by
    intro r j h0
    have heq : C ((p r ⟨0, hN⟩).eval (w : ℂ)) * q r j =
        C ((q r j).eval (w : ℂ)) * p r ⟨0, hN⟩ := sub_eq_zero.1 h0
    have hpw0 : (p r ⟨0, hN⟩).eval (w : ℂ) ≠ 0 := hpw_ne r ⟨0, hN⟩
    have hlhs : C ((p r ⟨0, hN⟩).eval (w : ℂ)) * q r j ≠ 0 :=
      mul_ne_zero (C_ne_zero.2 hpw0) (hq_ne r j)
    have hqw0 : (q r j).eval (w : ℂ) ≠ 0 := by
      intro hq0
      apply hlhs
      rw [heq, hq0, map_zero, zero_mul]
    apply hnonprop r j
    refine ⟨(p r ⟨0, hN⟩).eval (w : ℂ) / (q r j).eval (w : ℂ), ?_⟩
    have hmul := congrArg (fun f => C (((q r j).eval (w : ℂ))⁻¹) * f) heq
    have hinv : C (((q r j).eval (w : ℂ))⁻¹) * C ((q r j).eval (w : ℂ)) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hqw0, map_one]
    have hlhs' : C (((q r j).eval (w : ℂ))⁻¹) * (C ((p r ⟨0, hN⟩).eval (w : ℂ)) * q r j) =
        C ((p r ⟨0, hN⟩).eval (w : ℂ) / (q r j).eval (w : ℂ)) * q r j := by
      rw [← mul_assoc, ← map_mul, div_eq_mul_inv, mul_comm ((p r ⟨0, hN⟩).eval (w : ℂ))]
    rw [hlhs', ← mul_assoc, hinv, one_mul] at hmul
    exact hmul.symm
  have hD_deg : ∀ r j, (D r j).natDegree ≤ M := by
    intro r j
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (hq_deg r j)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (hp_deg r ⟨0, hN⟩)
  let Pu : ℂ[X] := ∏ r : Fin R, ∏ j : Fin N, D r j
  have hPu_ne : Pu ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun r _ => Finset.prod_ne_zero_iff.2 fun j _ => hD_ne r j
  have hPu_deg : Pu.natDegree ≤ R * N * M := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ _r : Fin R, (∏ j : Fin N, D _r j).natDegree
        ≤ ∑ _r : Fin R, N * M := by
          refine Finset.sum_le_sum fun r _ => (Polynomial.natDegree_prod_le _ _).trans ?_
          calc ∑ _j : Fin N, (D r _j).natDegree ≤ ∑ _j : Fin N, M :=
                Finset.sum_le_sum fun j _ => hD_deg r j
            _ = N * M := by simp
      _ = R * N * M := by simp [mul_assoc]
  obtain ⟨u, hu_le, hu_eval⟩ := exists_nat_le_eval_ne_zero hPu_ne hPu_deg
  have hDu_ne : ∀ r j, (D r j).eval (u : ℂ) ≠ 0 := by
    intro r j h0
    apply hu_eval
    simp only [Pu, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (Finset.prod_eq_zero (Finset.mem_univ j) h0)
  let L : Fin R → ℂ[X] := fun r =>
    ∏ i : Fin N, (C ((p r i).eval (u : ℂ)) + C ((p r i).eval (w : ℂ)) * X)
  let Rpoly : Fin R → ℂ[X] := fun r =>
    ∏ j : Fin N, (C ((q r j).eval (u : ℂ)) + C ((q r j).eval (w : ℂ)) * X)
  let Q : Fin R → ℂ[X] := fun r => (L r) ^ m - (Rpoly r) ^ m
  have hL_ne : ∀ r, L r ≠ 0 := by
    intro r
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    intro h0
    have hcoeff := congrArg (fun f : ℂ[X] => f.coeff 1) h0
    simp only [coeff_add, coeff_C_succ, coeff_C_mul_X, zero_add, coeff_zero] at hcoeff
    exact hpw_ne r i hcoeff
  have hL_deg : ∀ r, (L r).natDegree ≤ N := by
    intro r
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ _i : Fin N, (C ((p r _i).eval (u : ℂ)) + C ((p r _i).eval (w : ℂ)) * X).natDegree
        ≤ ∑ _i : Fin N, 1 := by
          refine Finset.sum_le_sum fun i _ => (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · simp
          · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      _ = N := by simp
  have hR_deg : ∀ r, (Rpoly r).natDegree ≤ N := by
    intro r
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ _j : Fin N, (C ((q r _j).eval (u : ℂ)) + C ((q r _j).eval (w : ℂ)) * X).natDegree
        ≤ ∑ _j : Fin N, 1 := by
          refine Finset.sum_le_sum fun j _ => (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · simp
          · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      _ = N := by simp
  have hQ_ne : ∀ r, Q r ≠ 0 := by
    intro r h0
    set t₀ : ℂ := -((p r ⟨0, hN⟩).eval (u : ℂ)) / ((p r ⟨0, hN⟩).eval (w : ℂ))
    have hpw0 := hpw_ne r ⟨0, hN⟩
    have hL0 : (L r).eval t₀ = 0 := by
      simp only [L, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hN⟩) ?_
      simp only [eval_add, eval_C, eval_mul, eval_X, t₀]
      field_simp
      ring
    have hR0 : (Rpoly r).eval t₀ ≠ 0 := by
      simp only [Rpoly, Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
      have hDu := hDu_ne r j
      simp only [D, eval_sub, eval_mul, eval_C] at hDu
      simp only [eval_add, eval_C, eval_mul, eval_X, t₀]
      intro hz
      apply hDu
      field_simp [hpw0] at hz
      linear_combination hz
    have hQ0 : (Q r).eval t₀ = 0 := by rw [h0, eval_zero]
    simp only [Q, eval_sub, eval_pow, hL0, zero_pow (by omega : m ≠ 0), zero_sub, neg_eq_zero] at hQ0
    exact pow_ne_zero m hR0 hQ0
  have hQ_deg : ∀ r, (Q r).natDegree ≤ m * N := by
    intro r
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left m (hL_deg r))
    · exact (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left m (hR_deg r))
  let Pt : ℂ[X] := ∏ r : Fin R, L r * Q r
  have hPt_ne : Pt ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun r _ => mul_ne_zero (hL_ne r) (hQ_ne r)
  have hPt_deg : Pt.natDegree ≤ R * (m + 1) * N := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ r : Fin R, (L r * Q r).natDegree
        ≤ ∑ _r : Fin R, (m + 1) * N := by
          refine Finset.sum_le_sum fun r _ => Polynomial.natDegree_mul_le.trans ?_
          have h1 := hL_deg r
          have h2 := hQ_deg r
          calc (L r).natDegree + (Q r).natDegree ≤ N + m * N := Nat.add_le_add h1 h2
            _ = (m + 1) * N := by ring
      _ = R * ((m + 1) * N) := by simp
      _ = R * (m + 1) * N := by ring
  obtain ⟨t, ht_le, ht_eval⟩ := exists_nat_le_eval_ne_zero hPt_ne hPt_deg
  refine ⟨u, w, t, hu_le, hw_le, ht_le, fun r => ?_⟩
  have ht_r : (L r).eval (t : ℂ) * (Q r).eval (t : ℂ) ≠ 0 := by
    intro h0
    apply ht_eval
    simp only [Pt, Polynomial.eval_prod, Polynomial.eval_mul]
    exact Finset.prod_eq_zero (Finset.mem_univ r) h0
  have hLr : (L r).eval (t : ℂ) ≠ 0 := left_ne_zero_of_mul ht_r
  have hQr : (Q r).eval (t : ℂ) ≠ 0 := right_ne_zero_of_mul ht_r
  have hL_ev : (L r).eval (t : ℂ) =
      ∏ i : Fin N, ((p r i).eval (u : ℂ) + (t : ℂ) * (p r i).eval (w : ℂ)) := by
    simp only [L, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [eval_add, eval_C, eval_mul, eval_X]
    ring
  have hR_ev : (Rpoly r).eval (t : ℂ) =
      ∏ j : Fin N, ((q r j).eval (u : ℂ) + (t : ℂ) * (q r j).eval (w : ℂ)) := by
    simp only [Rpoly, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [eval_add, eval_C, eval_mul, eval_X]
    ring
  refine ⟨hL_ev ▸ hLr, ?_⟩
  intro hpow
  apply hQr
  simp only [Q, eval_sub, eval_pow, hL_ev, hR_ev, hpow, sub_self]

/-- **Deterministic 3-parameter Vandermonde curve theorem** (`M2_TheoremB4_PA_HA.md` §6.1(2)).
Given `R` pairs of `N`-tuples of nonzero coefficient vectors `a r i, b r j : Fin M → ℂ` with
`a r 0` non-proportional to every `b r j`, there exist small integers `u, w ≤ R * N * M` and
`t ≤ R * (m + 1) * N` defining `c k = u^k + t w^k` where every `A_r(c) ≠ 0` and
`A_r(c)^m ≠ B_r(c)^m`. -/
theorem F_theta_vandermonde_3param {R N M m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    (a b : Fin R → Fin N → Fin M → ℂ)
    (ha_ne : ∀ r i, ∃ k : Fin M, a r i k ≠ 0)
    (hb_ne : ∀ r j, ∃ k : Fin M, b r j k ≠ 0)
    (hnonprop : ∀ (r : Fin R) (j : Fin N), ¬ ∃ c : ℂ, a r ⟨0, hN⟩ = fun k => c * b r j k) :
    ∃ u w t : ℕ,
      u ≤ R * N * M ∧ w ≤ R * N * M ∧ t ≤ R * (m + 1) * N ∧
      let c : Fin M → ℂ := fun k => (u : ℂ) ^ (k : ℕ) + (t : ℂ) * (w : ℂ) ^ (k : ℕ)
      ∀ r : Fin R,
        (∏ i : Fin N, ∑ k : Fin M, a r i k * c k) ≠ 0 ∧
        (∏ i : Fin N, ∑ k : Fin M, a r i k * c k) ^ m ≠
          (∏ j : Fin N, ∑ k : Fin M, b r j k * c k) ^ m := by
  let toPoly : (Fin M → ℂ) → ℂ[X] := fun v => ∑ k : Fin M, C (v k) * X ^ (k : ℕ)
  have hsum_coeff : ∀ (s : Finset (Fin M)) (f : Fin M → ℂ[X]) (m : ℕ),
      (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
    intro s f m
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]
  have hcoeff : ∀ (v : Fin M → ℂ) (k : Fin M), (toPoly v).coeff (k : ℕ) = v k := by
    intro v k
    dsimp only [toPoly]
    rw [hsum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      have : (k : ℕ) ≠ (k' : ℕ) := fun h => hk' (Fin.ext h).symm
      simp [this]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hne_toPoly : ∀ (v : Fin M → ℂ), (∃ k, v k ≠ 0) → toPoly v ≠ 0 := by
    rintro v ⟨k, hk⟩ h0
    apply hk
    rw [← hcoeff v k, h0, coeff_zero]
  have hdeg_toPoly : ∀ (v : Fin M → ℂ), (toPoly v).natDegree ≤ M := by
    intro v
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun k _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  let p : Fin R → Fin N → ℂ[X] := fun r i => toPoly (a r i)
  let q : Fin R → Fin N → ℂ[X] := fun r j => toPoly (b r j)
  have hnonprop_poly : ∀ r j, ¬ ∃ c : ℂ, p r ⟨0, hN⟩ = C c * q r j := by
    rintro r j ⟨c, hc⟩
    apply hnonprop r j
    refine ⟨c, funext fun k => ?_⟩
    have hck := congrArg (fun f : ℂ[X] => f.coeff (k : ℕ)) hc
    rw [coeff_C_mul] at hck
    dsimp only [p, q] at hck
    rwa [hcoeff, hcoeff] at hck
  obtain ⟨u, w, t, hu, hw, ht, hres⟩ := F_theta_vandermonde_3param_poly hN hm p q
    (fun r i => hne_toPoly _ (ha_ne r i)) (fun r i => hdeg_toPoly _)
    (fun r j => hne_toPoly _ (hb_ne r j)) (fun r j => hdeg_toPoly _) hnonprop_poly
  refine ⟨u, w, t, hu, hw, ht, ?_⟩
  intro c r
  have hev_a : ∀ i, (p r i).eval (u : ℂ) + (t : ℂ) * (p r i).eval (w : ℂ) =
      ∑ k : Fin M, a r i k * c k := by
    intro i
    simp only [p, toPoly, Polynomial.eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, c,
      Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hev_b : ∀ j, (q r j).eval (u : ℂ) + (t : ℂ) * (q r j).eval (w : ℂ) =
      ∑ k : Fin M, b r j k * c k := by
    intro j
    simp only [q, toPoly, Polynomial.eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, c,
      Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  obtain ⟨h1, h2⟩ := hres r
  constructor
  · simpa only [hev_a] using h1
  · simpa only [hev_a, hev_b] using h2

end Vandermonde3Param

/-! ### Section 5: `Theorem 0.1` single-exponential contract (without importing `WreathLift`) -/

/-- Single-exponential (`2^{O(n)} poly(inSize)`) Galois group computation contract (`Theorem 0.1`),
parameterized cleanly so `PhaseC_HA` modules need not import `WreathLift`. -/
def IsSingleExpGalAlg (galExp : PrimProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (Literature → PrimitiveLiterature →
      ∀ (h : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling h),
        GoodInput h a ℓ →
        genGroup ((galExp h a).run O) = GalLab h ℓ) ∧
    (AnsSizeBound O → ∃ K : ℕ, ∀ (h : ℤ[X]) (a : List (ℚ × ℚ)),
      (galExp h a).cost O ≤ 2 ^ (K * (h.natDegree + 1)) * (inSize h a + 2) ^ K)

/-- Small-order (`|G| ≤ n^8`) cutoff branch contract satisfied by `frontEndP` (`FrontEnd.lean`),
parameterized cleanly so `PhaseC_HA` modules need not import `FrontEnd`. -/
def IsPolyOrderCutoffAlg (frontEnd : BranchProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (Literature → PrimitiveLiterature → ∀ f a ℓ, GoodInput f a ℓ → IsPrimitiveGal f →
      (∀ gens, (frontEnd f a).run O = some gens → genGroup gens = GalLab f ℓ) ∧
      (Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 8 → ∃ gens, (frontEnd f a).run O = some gens)) ∧
    (AnsSizeBound O → ∃ K : ℕ, ∀ f a, (frontEnd f a).cost O ≤ K * (inSize f a + 2) ^ K)

/-! ### Section 6: Ported algebraic lemmas from `PrimitiveP_BCD.lean` -/

/-- Universal rank-1 idempotent tensor-partner uniqueness (`PrimitiveP_BCD.lean:92`):
given a rank-1 idempotent `u = c rᵀ` (`rᵀ c = 1`) and its partner `w = I - u`,
`det(u - w) = -1 ≠ 0`, and any rank-1 idempotent `v = c_v r_vᵀ` (`r_vᵀ c_v = 1`)
orthogonal to both `r` and `c` equals `I - u`. -/
theorem universal_tensor_partner_unique {K : Type*} [Field K]
    (c1 c2 r1 r2 cv1 cv2 rv1 rv2 : K)
    (hrc : r1 * c1 + r2 * c2 = 1)
    (hrvcv : rv1 * cv1 + rv2 * cv2 = 1) :
    ((2 * c1 * r1 - 1) * (2 * c2 * r2 - 1) - (2 * c1 * r2) * (2 * c2 * r1) = -1) ∧
    (r1 * cv1 + r2 * cv2 = 0 → rv1 * c1 + rv2 * c2 = 0 →
      cv1 * rv1 = 1 - c1 * r1 ∧ cv1 * rv2 = -c1 * r2 ∧
      cv2 * rv1 = -c2 * r1 ∧ cv2 * rv2 = 1 - c2 * r2) := by
  constructor
  · calc (2 * c1 * r1 - 1) * (2 * c2 * r2 - 1) - (2 * c1 * r2) * (2 * c2 * r1)
        = 1 - 2 * (r1 * c1 + r2 * c2) := by ring
      _ = 1 - 2 * 1 := by rw [hrc]
      _ = -1 := by ring
  · intro h1 h2
    let A : Matrix (Fin 2) (Fin 2) K := !![c1, cv1; c2, cv2]
    let B : Matrix (Fin 2) (Fin 2) K := !![r1, r2; rv1, rv2]
    have hBA : B * A = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, B, Matrix.mul_apply, Fin.sum_univ_two, hrc, hrvcv, h1, h2]
    have hAB : A * B = 1 := mul_eq_one_comm.mp hBA
    have h00 := congrArg (fun M => M 0 0) hAB
    have h01 := congrArg (fun M => M 0 1) hAB
    have h10 := congrArg (fun M => M 1 0) hAB
    have h11 := congrArg (fun M => M 1 1) hAB
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination h00
    · linear_combination h01
    · linear_combination h10
    · linear_combination h11

/-- `F3.alt` root-scalar constancy lemma (`PrimitiveP_BCD.lean:130`): if a linear map `T`
scales linearly independent vectors `u, v` and `u + v` by `lu, lv, luv`, all three scalars are
equal. -/
theorem f3alt_root_scalar_const {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) {u v : V} (hind : ∀ a b : K, a • u + b • v = 0 → a = 0 ∧ b = 0)
    (lu lv luv : K) (hu : T u = lu • u) (hv : T v = lv • v) (huv : T (u + v) = luv • (u + v)) :
    lu = luv ∧ lv = luv := by
  have h1 : (lu - luv) • u + (lv - luv) • v = 0 := by
    have hadd : T (u + v) = lu • u + lv • v := by rw [map_add, hu, hv]
    rw [huv, smul_add] at hadd
    calc (lu - luv) • u + (lv - luv) • v
        = (lu • u + lv • v) - (luv • u + luv • v) := by
            rw [sub_smul, sub_smul]; abel
      _ = 0 := sub_eq_zero.mpr hadd.symm
  obtain ⟨hdu, hdv⟩ := hind (lu - luv) (lv - luv) h1
  exact ⟨sub_eq_zero.mp hdu, sub_eq_zero.mp hdv⟩

/-! ### Section 7: Shared group-theoretic and arithmetic lemmas -/

section SharedGroupArith

open Finset

/-- Every `g ∈ GammaL (ZMod p) W` is `(ZMod p)`-linear. -/
lemma mem_gammaL_zmod_linearEquiv {p : ℕ} [Fact p.Prime] {W : Type*}
    [AddCommGroup W] [Module (ZMod p) W] {g : Perm W} (hg : g ∈ GammaL (ZMod p) W) :
    ∃ L : W ≃ₗ[ZMod p] W, ∀ x, g x = L x := by
  obtain ⟨σ, hadd, hsmul⟩ := hg
  have hσ : σ = RingEquiv.refl (ZMod p) := by
    ext r
    have hr : r = (r.val : ZMod p) := (ZMod.natCast_zmod_val r).symm
    rw [hr, map_natCast, RingEquiv.refl_apply, ZMod.natCast_zmod_val]
  have hsmul' : ∀ (r : ZMod p) (x : W), g (r • x) = (RingHom.id (ZMod p)) r • g x := by
    intro r x; change g (r • x) = r • g x; rw [hsmul, hσ]; rfl
  refine ⟨LinearEquiv.mk (LinearMap.mk (AddHom.mk g hadd) hsmul') g.symm g.left_inv g.right_inv,
    fun _ => rfl⟩

/-- `alternatingGroup (Fin c)` acts 2-transitively for `4 ≤ c`. -/
lemma alternatingGroup_two_trans {c : ℕ} (hc : 4 ≤ c) (a b i j : Fin c) (hab : a ≠ b) (hij : i ≠ j) :
    ∃ σ ∈ alternatingGroup (Fin c), σ a = i ∧ σ b = j := by
  classical
  let τ₁ : Perm (Fin c) := Equiv.swap a i
  let τ₂ : Perm (Fin c) := Equiv.swap (τ₁ b) j * τ₁
  have hτ₁a : τ₁ a = i := Equiv.swap_apply_left a i
  have hτ₁b_ne_i : τ₁ b ≠ i := by rw [← hτ₁a]; exact τ₁.injective.ne hab.symm
  have hτ₂a : τ₂ a = i := by
    simp [τ₂, hτ₁a, Equiv.swap_apply_of_ne_of_ne hτ₁b_ne_i.symm hij]
  have hτ₂b : τ₂ b = j := by simp [τ₂, Equiv.swap_apply_left]
  by_cases hsign : Equiv.Perm.sign τ₂ = 1
  · exact ⟨τ₂, Equiv.Perm.mem_alternatingGroup.2 hsign, hτ₂a, hτ₂b⟩
  · have hcard : ({i, j}ᶜ : Finset (Fin c)).card ≥ 2 := by
      rw [Finset.card_compl, Finset.card_pair hij, Fintype.card_fin]; omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 hcard
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hu hv
    let σ := Equiv.swap u v * τ₂
    have hsign_neg : Equiv.Perm.sign τ₂ = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ₂) with h1 | hm1
      · exact absurd h1 hsign
      · exact hm1
    refine ⟨σ, Equiv.Perm.mem_alternatingGroup.2 ?_, ?_, ?_⟩
    · simp [σ, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap huv, hsign_neg]
    · simp [σ, hτ₂a, Equiv.swap_apply_of_ne_of_ne (Ne.symm hu.1) (Ne.symm hv.1)]
    · simp [σ, hτ₂b, Equiv.swap_apply_of_ne_of_ne (Ne.symm hu.2) (Ne.symm hv.2)]

/-- Helper: `π * swap a b * π⁻¹ = swap (π a) (π b)`. -/
lemma perm_conj_swap {α : Type*} [DecidableEq α] (π : Perm α) (a b : α) :
    π * Equiv.swap a b * π⁻¹ = Equiv.swap (π a) (π b) := by
  have hinv : ∀ y z : α, π⁻¹ y = z ↔ y = π z := fun y z => Equiv.symm_apply_eq π
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all [hinv]

/-- For `5 ≤ c`, `alternatingGroup (Fin c)` is 2-generated (`(0, 1, 2)` and a cyclic shift). -/
lemma alternatingGroup_two_gen {c : ℕ} (hc : 5 ≤ c) :
    ∃ s t : alternatingGroup (Fin c), Subgroup.closure {s, t} = ⊤ := by
  classical
  let i0 : Fin c := ⟨0, by omega⟩
  let i1 : Fin c := ⟨1, by omega⟩
  let i2 : Fin c := ⟨2, by omega⟩
  let tElem (k : Fin c) : Perm (Fin c) := if k = i0 ∨ k = i1 then 1 else Equiv.swap i0 i1 * Equiv.swap i0 k
  have htElem_alt : ∀ k, tElem k ∈ alternatingGroup (Fin c) := fun k => by
    dsimp [tElem]; split_ifs with hk
    · exact Subgroup.one_mem _
    · push_neg at hk
      rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul,
        Equiv.Perm.sign_swap (by simp [Fin.ext_iff, i0, i1]), Equiv.Perm.sign_swap hk.1.symm]
      norm_num
  have htElem_gen : ∀ H : Subgroup (alternatingGroup (Fin c)),
      (∀ k : Fin c, ⟨tElem k, htElem_alt k⟩ ∈ H) → H = ⊤ := by
    intro H hH
    rw [eq_top_iff]; intro σ _
    have hmem : (σ : Perm (Fin c)) ∈ Subgroup.closure {g : Perm (Fin c) | g ∈ dswapGens c} := by
      rw [closure_dswapGens]; exact σ.2
    have hsw : ∀ a b : Fin c, a ≠ i0 → b ≠ i0 →
        ∃ z ∈ H, (z : Perm (Fin c)) = Equiv.swap i0 a * Equiv.swap i0 b := by
      intro a b ha hb
      refine ⟨⟨tElem a, htElem_alt a⟩⁻¹ * ⟨tElem b, htElem_alt b⟩,
        H.mul_mem (H.inv_mem (hH a)) (hH b), ?_⟩
      change (tElem a)⁻¹ * tElem b = _
      by_cases ha1 : a = i1 <;> by_cases hb1 : b = i1
      · subst ha1; subst hb1; simp [tElem, i0, i1]
      · subst ha1; simp [tElem, i0, i1, hb, hb1]
      · subst hb1; simp [tElem, i0, i1, ha, ha1, mul_inv_rev]
      · simp [tElem, ha, ha1, hb, hb1, mul_inv_rev, mul_assoc]
    have hconj_swap : ∀ u v : Fin c, u ≠ i0 → v ≠ i0 → u ≠ v →
        Equiv.swap i0 u * Equiv.swap i0 v * Equiv.swap i0 u = Equiv.swap u v := by
      intro u v hu hv huv
      ext x
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    have hsub : ∀ g : Perm (Fin c), DSwap g → ∃ z ∈ H, (z : Perm (Fin c)) = g := by
      rintro g ⟨a, b, e, d, hab, hed, rfl⟩
      have hpart₁ : ∀ {x y : Fin c}, x ≠ y → (x = i0 ∧ y ≠ i0) ∨ (y = i0 ∧ x ≠ i0) ∨ (x ≠ i0 ∧ y ≠ i0) := by
        intro x y hxy; by_cases hx : x = i0; exact Or.inl ⟨hx, hx ▸ hxy.symm⟩
        by_cases hy : y = i0; exact Or.inr (Or.inl ⟨hy, hx⟩); exact Or.inr (Or.inr ⟨hx, hy⟩)
      have hswap_left_i0 : ∀ {b' e' d' : Fin c}, b' ≠ i0 → e' ≠ d' →
          ∃ z ∈ H, (z : Perm (Fin c)) = Equiv.swap i0 b' * Equiv.swap e' d' := by
        intro b' e' d' hb' hed'
        rcases hpart₁ hed' with ⟨rfl, hd'⟩ | ⟨rfl, he'⟩ | ⟨he', hd'⟩
        · exact hsw b' d' hb' hd'
        · rw [Equiv.swap_comm e' i0]; exact hsw b' e' hb' he'
        · obtain ⟨z1, hz1, h1⟩ := hsw b' e' hb' he'
          obtain ⟨z2, hz2, h2⟩ := hsw d' e' hd' he'
          refine ⟨z1 * z2, H.mul_mem hz1 hz2, ?_⟩
          rw [Subgroup.coe_mul, h1, h2, ← hconj_swap e' d' he' hd' hed']
          group
      have hswap_right_i0 : ∀ {a' b' d' : Fin c}, a' ≠ b' → a' ≠ i0 → b' ≠ i0 → d' ≠ i0 →
          ∃ z ∈ H, (z : Perm (Fin c)) = Equiv.swap a' b' * Equiv.swap i0 d' := by
        intro a' b' d' hab' ha' hb' hd'
        obtain ⟨z1, hz1, h1⟩ := hsw a' b' ha' hb'
        obtain ⟨z2, hz2, h2⟩ := hsw a' d' ha' hd'
        refine ⟨z1 * z2, H.mul_mem hz1 hz2, ?_⟩
        rw [Subgroup.coe_mul, h1, h2, ← hconj_swap a' b' ha' hb' hab']
        group
      rcases hpart₁ hab with ⟨rfl, hb0⟩ | ⟨rfl, ha0⟩ | ⟨ha0, hb0⟩
      · exact hswap_left_i0 hb0 hed
      · rw [Equiv.swap_comm a i0]; exact hswap_left_i0 ha0 hed
      · rcases hpart₁ hed with ⟨rfl, hd0⟩ | ⟨rfl, he0⟩ | ⟨he0, hd0⟩
        · exact hswap_right_i0 hab ha0 hb0 hd0
        · rw [Equiv.swap_comm e i0]; exact hswap_right_i0 hab ha0 hb0 he0
        · obtain ⟨z1, hz1, h1⟩ := hsw a b ha0 hb0
          obtain ⟨z2, hz2, h2⟩ := hsw a e ha0 he0
          obtain ⟨z3, hz3, h3⟩ := hsw d e hd0 he0
          refine ⟨z1 * z2 * z3, H.mul_mem (H.mul_mem hz1 hz2) hz3, ?_⟩
          rw [Subgroup.coe_mul, Subgroup.coe_mul, h1, h2, h3,
            ← hconj_swap a b ha0 hb0 hab, ← hconj_swap e d he0 hd0 hed]
          group
    have hall : ∀ g ∈ Subgroup.closure {g : Perm (Fin c) | g ∈ dswapGens c},
        ∃ z ∈ H, (z : Perm (Fin c)) = g := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem x hx => exact hsub x (mem_dswapGens.1 hx)
      | one => exact ⟨1, H.one_mem, rfl⟩
      | mul _ _ _ _ ih1 ih2 =>
        obtain ⟨z1, hz1, h1⟩ := ih1; obtain ⟨z2, hz2, h2⟩ := ih2
        exact ⟨z1 * z2, H.mul_mem hz1 hz2, by simp [h1, h2]⟩
      | inv _ _ ih =>
        obtain ⟨z, hz, h⟩ := ih
        exact ⟨z⁻¹, H.inv_mem hz, by simp [h]⟩
    obtain ⟨z, hz, hze⟩ := hall σ.1 hmem
    rwa [Subtype.ext hze.symm]
  let s : alternatingGroup (Fin c) := ⟨tElem i2, htElem_alt i2⟩
  by_cases hodd : c % 2 = 1
  · let tRot : Perm (Fin c) := finRotate c
    have htRot_alt : tRot ∈ alternatingGroup (Fin c) := by
      rcases (Nat.even_or_odd c) with ⟨k, hk⟩ | ⟨k, hk⟩
      · omega
      · subst hk; exact Equiv.Perm.finRotate_bit1_mem_alternatingGroup
    let t : alternatingGroup (Fin c) := ⟨tRot, htRot_alt⟩
    refine ⟨s, t, htElem_gen _ fun k => ?_⟩
    set H := Subgroup.closure ({s, t} : Set (alternatingGroup (Fin c)))
    have hs_mem : s ∈ H := Subgroup.subset_closure (Or.inl rfl)
    have ht_mem : t ∈ H := Subgroup.subset_closure (Or.inr rfl)
    have htRot_step : ∀ x : Fin c, (tRot x).1 = (x.1 + 1) % c := by
      rcases c with _ | c'
      · omega
      · rintro ⟨xk, hxk⟩
        by_cases hlt : xk < c'
        · dsimp [tRot]; rw [finRotate_of_lt hlt]; exact (Nat.mod_eq_of_lt (by omega)).symm
        · have hx_eq : xk = c' := by omega
          subst hx_eq; dsimp [tRot]; rw [finRotate_last']; simp
    have hpow : ∀ (j : ℕ) (x : Fin c), (tRot ^ j) x = ⟨(x.1 + j) % c, Nat.mod_lt _ (by omega)⟩ := by
      intro j
      induction j with
      | zero => intro x; ext; simp [Nat.mod_eq_of_lt x.isLt]
      | succ m ih =>
        intro x
        rw [pow_succ', Perm.mul_apply, ih]
        ext; rw [htRot_step]; simp [Nat.mod_add_mod, add_assoc]
    have hu : ∀ j : ℕ, ∃ z ∈ H, (z : Perm (Fin c)) =
        Equiv.swap ⟨j % c, Nat.mod_lt _ (by omega)⟩ ⟨(j + 1) % c, Nat.mod_lt _ (by omega)⟩ *
          Equiv.swap ⟨j % c, Nat.mod_lt _ (by omega)⟩ ⟨(j + 2) % c, Nat.mod_lt _ (by omega)⟩ := by
      intro j
      refine ⟨t ^ j * s * (t ^ j)⁻¹,
        H.mul_mem (H.mul_mem (H.pow_mem ht_mem j) hs_mem) (H.inv_mem (H.pow_mem ht_mem j)), ?_⟩
      change (tRot ^ j) * tElem i2 * (tRot ^ j)⁻¹ = _
      have hs2 : tElem i2 = Equiv.swap i0 i1 * Equiv.swap i0 i2 := by simp [tElem, i0, i1, i2]
      have heq : (tRot ^ j) * (Equiv.swap i0 i1 * Equiv.swap i0 i2) * (tRot ^ j)⁻¹ =
          ((tRot ^ j) * Equiv.swap i0 i1 * (tRot ^ j)⁻¹) *
            ((tRot ^ j) * Equiv.swap i0 i2 * (tRot ^ j)⁻¹) := by group
      rw [hs2, heq, perm_conj_swap, perm_conj_swap]
      simp [hpow, i0, i1, i2, Nat.add_comm]
    have hind : ∀ m : ℕ, (hm : m < c) → ⟨tElem ⟨m, hm⟩, htElem_alt _⟩ ∈ H := by
      intro m hm
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ 4 ≤ m) with rfl | rfl | rfl | rfl | hm4
        · convert H.one_mem; ext; simp [tElem, i0]
        · convert H.one_mem; ext; simp [tElem, i1]
        · exact hs_mem
        · obtain ⟨u₁, hu₁, hu₁_eq⟩ := hu 1
          let i3 : Fin c := ⟨3, hm⟩
          have hc1 : (1 % c) = 1 := Nat.mod_eq_of_lt (by omega)
          have hc2 : (2 % c) = 2 := Nat.mod_eq_of_lt (by omega)
          have hc3 : (3 % c) = 3 := Nat.mod_eq_of_lt hm
          have hfin_ne : ∀ a b : ℕ, (ha : a < c) → (hb : b < c) → a ≠ b →
              (⟨a, ha⟩ : Fin c) ≠ ⟨b, hb⟩ := fun a b ha hb hab h => hab (congrArg Fin.val h)
          have h12 : i1 ≠ i2 := hfin_ne 1 2 (by omega) (by omega) (by decide)
          have h13 : i1 ≠ i3 := hfin_ne 1 3 (by omega) hm (by decide)
          have h23 : i2 ≠ i3 := hfin_ne 2 3 (by omega) hm (by decide)
          have h01 : i0 ≠ i1 := hfin_ne 0 1 (by omega) (by omega) (by decide)
          have h02 : i0 ≠ i2 := hfin_ne 0 2 (by omega) (by omega) (by decide)
          have h03 : i0 ≠ i3 := hfin_ne 0 3 (by omega) hm (by decide)
          have hu₁_eq' : (u₁ : Perm (Fin c)) = Equiv.swap i1 i2 * Equiv.swap i1 i3 := by
            rw [hu₁_eq]; simp only [hc1, hc2, hc3]; rfl
          have hu₁0 : (u₁ : Perm (Fin c)) i0 = i0 := by
            rw [hu₁_eq', Equiv.Perm.mul_apply,
              Equiv.swap_apply_of_ne_of_ne h01 h03,
              Equiv.swap_apply_of_ne_of_ne h01 h02]
          have hu₁1 : (u₁ : Perm (Fin c)) i1 = i3 := by
            rw [hu₁_eq', Equiv.Perm.mul_apply, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm]
          have hu₁2 : (u₁ : Perm (Fin c)) i2 = i1 := by
            rw [hu₁_eq', Equiv.Perm.mul_apply,
              Equiv.swap_apply_of_ne_of_ne h12.symm h23,
              Equiv.swap_apply_right]
          have hconj : (u₁ * s * u₁⁻¹)⁻¹ = (⟨tElem i3, htElem_alt i3⟩ : alternatingGroup (Fin c)) := by
            apply Subtype.ext
            have h3 : i3 ≠ i0 ∧ i3 ≠ i1 := ⟨by simp [Fin.ext_iff, i0, i3], by simp [Fin.ext_iff, i1, i3]⟩
            have hs2 : (s : Perm (Fin c)) = Equiv.swap i0 i1 * Equiv.swap i0 i2 := by
              simp [s, tElem, i0, i1, i2]
            have hconj1 : (u₁ : Perm (Fin c)) * (s : Perm (Fin c)) * (u₁ : Perm (Fin c))⁻¹ =
                Equiv.swap i0 i3 * Equiv.swap i0 i1 := by
              have hsp : (u₁ : Perm _) * (Equiv.swap i0 i1 * Equiv.swap i0 i2) * (u₁ : Perm _)⁻¹ =
                  ((u₁ : Perm _) * Equiv.swap i0 i1 * (u₁ : Perm _)⁻¹) *
                  ((u₁ : Perm _) * Equiv.swap i0 i2 * (u₁ : Perm _)⁻¹) := by group
              rw [hs2, hsp, perm_conj_swap, perm_conj_swap, hu₁0, hu₁1, hu₁2]
            rw [Subgroup.coe_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hconj1,
              mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv]
            simp [tElem, h3.1, h3.2, i3]
          rw [← hconj]
          exact H.inv_mem (H.mul_mem (H.mul_mem hu₁ hs_mem) (H.inv_mem hu₁))
        · obtain ⟨k', hk', hk3⟩ : ∃ k', m = k' + 1 ∧ 3 ≤ k' := ⟨m - 1, by omega, by omega⟩
          subst hk'
          have hk_mem := ih k' (by omega) (by omega)
          obtain ⟨uk, huk, huk_eq⟩ := hu (k' - 1)
          have h1 : (⟨(k' - 1) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = ⟨k' - 1, by omega⟩ :=
            Fin.ext (Nat.mod_eq_of_lt (by omega))
          have h2 : (⟨(k' - 1 + 1) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = ⟨k', by omega⟩ :=
            Fin.ext (by rw [Nat.sub_add_cancel (by omega)]; exact Nat.mod_eq_of_lt (by omega))
          have h3 : (⟨(k' - 1 + 2) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = ⟨k' + 1, hm⟩ :=
            Fin.ext (by rw [show k' - 1 + 2 = k' + 1 by omega]; exact Nat.mod_eq_of_lt hm)
          have huk_eq' : (uk : Perm (Fin c)) =
              Equiv.swap ⟨k' - 1, by omega⟩ ⟨k', by omega⟩ *
              Equiv.swap ⟨k' - 1, by omega⟩ ⟨k' + 1, hm⟩ := by
            rw [huk_eq, h1, h2, h3]
          have hne_pair : ∀ (x y : ℕ) (hx : x < c) (hy : y < c), x ≠ y →
              (⟨x, hx⟩ : Fin c) ≠ ⟨y, hy⟩ := fun x y hx hy h e => h (congrArg Fin.val e)
          have huk_inv_0 : ((uk⁻¹ : alternatingGroup (Fin c)) : Perm (Fin c)) i0 = i0 := by
            rw [Subgroup.coe_inv, Equiv.Perm.inv_eq_iff_eq, huk_eq', Equiv.Perm.mul_apply,
              Equiv.swap_apply_of_ne_of_ne (hne_pair 0 (k' - 1) (by omega) (by omega) (by omega))
                (hne_pair 0 (k' + 1) (by omega) hm (by omega)),
              Equiv.swap_apply_of_ne_of_ne (hne_pair 0 (k' - 1) (by omega) (by omega) (by omega))
                (hne_pair 0 k' (by omega) (by omega) (by omega))]
          have huk_inv_1 : ((uk⁻¹ : alternatingGroup (Fin c)) : Perm (Fin c)) i1 = i1 := by
            rw [Subgroup.coe_inv, Equiv.Perm.inv_eq_iff_eq, huk_eq', Equiv.Perm.mul_apply,
              Equiv.swap_apply_of_ne_of_ne (hne_pair 1 (k' - 1) (by omega) (by omega) (by omega))
                (hne_pair 1 (k' + 1) (by omega) hm (by omega)),
              Equiv.swap_apply_of_ne_of_ne (hne_pair 1 (k' - 1) (by omega) (by omega) (by omega))
                (hne_pair 1 k' (by omega) (by omega) (by omega))]
          have huk_inv_k' : ((uk⁻¹ : alternatingGroup (Fin c)) : Perm (Fin c)) ⟨k', by omega⟩ =
              ⟨k' + 1, hm⟩ := by
            rw [Subgroup.coe_inv, Equiv.Perm.inv_eq_iff_eq, huk_eq', Equiv.Perm.mul_apply,
              Equiv.swap_apply_right, Equiv.swap_apply_left]
          have hgoal : (⟨tElem ⟨k' + 1, hm⟩, htElem_alt _⟩ : alternatingGroup (Fin c)) =
              uk⁻¹ * ⟨tElem ⟨k', by omega⟩, htElem_alt _⟩ * uk := by
            apply Subtype.ext
            have hne01a : (⟨k' + 1, hm⟩ : Fin c) ≠ i0 ∧ (⟨k' + 1, hm⟩ : Fin c) ≠ i1 := by
              simp [Fin.ext_iff, i0, i1]; omega
            have hne01b : (⟨k', by omega⟩ : Fin c) ≠ i0 ∧ (⟨k', by omega⟩ : Fin c) ≠ i1 := by
              simp [Fin.ext_iff, i0, i1]; omega
            have hsp : ((uk⁻¹ : alternatingGroup (Fin c)) : Perm _) *
                (Equiv.swap i0 i1 * Equiv.swap i0 ⟨k', by omega⟩) *
                ((uk⁻¹ : alternatingGroup (Fin c)) : Perm _)⁻¹ =
                (((uk⁻¹ : alternatingGroup (Fin c)) : Perm _) * Equiv.swap i0 i1 *
                  ((uk⁻¹ : alternatingGroup (Fin c)) : Perm _)⁻¹) *
                (((uk⁻¹ : alternatingGroup (Fin c)) : Perm _) * Equiv.swap i0 ⟨k', by omega⟩ *
                  ((uk⁻¹ : alternatingGroup (Fin c)) : Perm _)⁻¹) := by group
            simp only [Subgroup.coe_mul, tElem, hne01a.1, hne01a.2, hne01b.1, hne01b.2,
              or_self, ↓reduceIte]
            have huk_inv_inv : (uk : Perm (Fin c)) = ((uk⁻¹ : alternatingGroup (Fin c)) : Perm _)⁻¹ := by
              rw [Subgroup.coe_inv, inv_inv]
            rw [huk_inv_inv, hsp, perm_conj_swap, perm_conj_swap, huk_inv_0, huk_inv_1, huk_inv_k']
          rw [hgoal]
          exact H.mul_mem (H.mul_mem (H.inv_mem huk) hk_mem) huk
    exact hind k.1 k.isLt
  · let tRot1 : Perm (Fin c) :=
      { toFun := fun k =>
          if h0 : k.1 = 0 then k
          else if hlast : k.1 + 1 = c then ⟨1, by omega⟩
          else ⟨k.1 + 1, by omega⟩
        invFun := fun k =>
          if h0 : k.1 = 0 then k
          else if h1 : k.1 = 1 then ⟨c - 1, by omega⟩
          else ⟨k.1 - 1, by omega⟩
        left_inv := fun k => by
          dsimp
          by_cases h0 : k.1 = 0
          · simp [h0]
          · by_cases hlast : k.1 + 1 = c
            · simp [h0, hlast]; ext; simp; omega
            · simp [h0, hlast]
              try (split_ifs with h1 <;> ext <;> simp_all)
        right_inv := fun k => by
          dsimp
          by_cases h0 : k.1 = 0
          · simp [h0]
          · by_cases h1 : k.1 = 1
            · simp [h1]
              split_ifs with hc1 <;> ext <;> simp_all
              all_goals omega
            · simp [h0, h1]
              split_ifs with hlast <;> ext <;> simp_all
              all_goals omega }
    have htRot1_alt : tRot1 ∈ alternatingGroup (Fin c) := by
      rw [Equiv.Perm.mem_alternatingGroup]
      have hc_sub : c - 1 = 2 * ((c - 2) / 2) + 1 := by omega
      let emb : Fin (c - 1) ↪ Fin c :=
        ⟨fun j => ⟨j.1 + 1, by omega⟩, fun a b h => by
          ext; have h' := congrArg Fin.val h; dsimp at h'; omega⟩
      have hvia : tRot1 = (finRotate (c - 1)).viaEmbedding emb := by
        ext k
        by_cases hk0 : k.1 = 0
        · have hnot : k ∉ Set.range emb := by
            rintro ⟨j, hj⟩; have hv := congrArg Fin.val hj; change j.1 + 1 = k.1 at hv; omega
          change (tRot1 k).1 = (((finRotate (c - 1)).viaEmbedding emb) k).1
          rw [(finRotate (c - 1)).viaEmbedding_apply_of_notMem emb k hnot]
          dsimp [tRot1]; simp [hk0]
        · let j : Fin (c - 1) := ⟨k.1 - 1, by omega⟩
          have hj : emb j = k := by ext; change (k.1 - 1) + 1 = k.1; omega
          change (tRot1 k).1 = (((finRotate (c - 1)).viaEmbedding emb) k).1
          conv_rhs => rw [← hj, Equiv.Perm.viaEmbedding_apply]
          have hfin_all : ∀ n : ℕ, 1 ≤ n → ∀ y : Fin n, (finRotate n y).1 = (y.1 + 1) % n := by
            intro n hn
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
            intro y
            by_cases hlt : y.1 < m
            · rw [finRotate_of_lt hlt]; exact (Nat.mod_eq_of_lt (by omega)).symm
            · have hy_eq : y = ⟨m, Nat.lt_succ_self m⟩ :=
                Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ y.isLt) (Nat.not_lt.1 hlt))
              rw [hy_eq, finRotate_last']; simp
          have hfin := hfin_all (c - 1) (by omega) j
          change (tRot1 k).1 = (finRotate (c - 1) j).1 + 1
          rw [hfin]
          dsimp [tRot1, j]
          simp only [hk0, ↓reduceDIte]
          by_cases hlast : k.1 + 1 = c
          · simp only [hlast, ↓reduceDIte]
            change 1 = (k.1 - 1 + 1) % (c - 1) + 1
            have : (k.1 - 1 + 1) % (c - 1) = 0 := by
              rw [Nat.sub_add_cancel (by omega), show k.1 = c - 1 by omega, Nat.mod_self]
            omega
          · simp only [hlast, ↓reduceDIte]
            change k.1 + 1 = (k.1 - 1 + 1) % (c - 1) + 1
            have : (k.1 - 1 + 1) % (c - 1) = k.1 := by
              rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
      rw [hvia, Equiv.Perm.viaEmbedding, Equiv.Perm.sign_extendDomain, ← Equiv.Perm.mem_alternatingGroup, hc_sub]
      exact Equiv.Perm.finRotate_bit1_mem_alternatingGroup
    let t : alternatingGroup (Fin c) := ⟨tRot1, htRot1_alt⟩
    refine ⟨s, t, htElem_gen _ fun k => ?_⟩
    set H := Subgroup.closure ({s, t} : Set (alternatingGroup (Fin c)))
    have hs_mem : s ∈ H := Subgroup.subset_closure (Or.inl rfl)
    have ht_mem : t ∈ H := Subgroup.subset_closure (Or.inr rfl)
    have ht0 : ∀ j : ℕ, (tRot1 ^ j) i0 = i0 := by
      intro j; induction j with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', Perm.mul_apply, ih]
        ext; change (tRot1 i0).1 = 0; simp [tRot1, i0]
    have htpow : ∀ (j : ℕ) (hj : j < c - 1), (tRot1 ^ j) i1 = ⟨j + 1, by omega⟩ := by
      intro j hj
      induction j with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', Perm.mul_apply, ih (by omega)]
        ext; change (tRot1 ⟨m + 1, by omega⟩).1 = m + 2
        dsimp [tRot1]; simp [show m + 1 ≠ 0 by omega, show m + 1 + 1 ≠ c by omega]
    have htpow2 : ∀ (j : ℕ) (hj : j < c - 2), (tRot1 ^ j) i2 = ⟨j + 2, by omega⟩ := by
      intro j hj
      have hi12 : tRot1 i1 = i2 := by
        ext; change (tRot1 i1).1 = 2; dsimp [tRot1, i1]; simp [show (1 : ℕ) ≠ 0 by omega, show 1 + 1 ≠ c by omega]
      rw [← hi12, ← Perm.mul_apply, ← pow_succ]
      exact htpow (j + 1) (by omega)
    have hu : ∀ (m : ℕ) (hm : m < c - 2), ∃ z ∈ H, (z : Perm (Fin c)) =
        Equiv.swap i0 ⟨m + 1, by omega⟩ * Equiv.swap i0 ⟨m + 2, by omega⟩ := by
      intro m hm
      refine ⟨t ^ m * s * (t ^ m)⁻¹,
        H.mul_mem (H.mul_mem (H.pow_mem ht_mem m) hs_mem) (H.inv_mem (H.pow_mem ht_mem m)), ?_⟩
      change (tRot1 ^ m) * tElem i2 * (tRot1 ^ m)⁻¹ = _
      have hs2 : tElem i2 = Equiv.swap i0 i1 * Equiv.swap i0 i2 := by simp [tElem, i0, i1, i2]
      have heq : (tRot1 ^ m) * (Equiv.swap i0 i1 * Equiv.swap i0 i2) * (tRot1 ^ m)⁻¹ =
          ((tRot1 ^ m) * Equiv.swap i0 i1 * (tRot1 ^ m)⁻¹) *
            ((tRot1 ^ m) * Equiv.swap i0 i2 * (tRot1 ^ m)⁻¹) := by group
      rw [hs2, heq, perm_conj_swap, perm_conj_swap, ht0 m, htpow m (by omega), htpow2 m hm]
    have hind : ∀ m : ℕ, (hm : m < c) → ⟨tElem ⟨m, hm⟩, htElem_alt _⟩ ∈ H := by
      intro m hm
      induction m with
      | zero => convert H.one_mem; ext; simp [tElem, i0]
      | succ m ih =>
        rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with rfl | rfl | hm2
        · convert H.one_mem; ext; simp [tElem, i1]
        · exact hs_mem
        · have hm_mem := ih (by omega)
          obtain ⟨um, hum, hum_eq⟩ := hu (m - 1) (by omega)
          have hgoal : (⟨tElem ⟨m + 1, hm⟩, htElem_alt _⟩ : alternatingGroup (Fin c)) =
              ⟨tElem ⟨m, by omega⟩, htElem_alt _⟩ * um := by
            ext x
            have ha : (⟨m + 1, hm⟩ : Fin c) ≠ i0 ∧ (⟨m + 1, hm⟩ : Fin c) ≠ i1 := by
              simp [Fin.ext_iff, i0, i1]; omega
            have hb : (⟨m, by omega⟩ : Fin c) ≠ i0 ∧ (⟨m, by omega⟩ : Fin c) ≠ i1 := by
              simp [Fin.ext_iff, i0, i1]; omega
            simp only [tElem, ha.1, ha.2, hb.1, hb.2, or_self, ↓reduceIte, Subgroup.coe_mul, hum_eq]
            have h1 : m - 1 + 1 = m := by omega
            have h2 : m - 1 + 2 = m + 1 := by omega
            simp only [h1, h2, mul_assoc, ← mul_assoc (Equiv.swap i0 ⟨m, _⟩),
              Equiv.swap_mul_self, one_mul]
          rw [hgoal]; exact H.mul_mem hm_mem hum
    exact hind k.1 k.isLt

/-- If prime `q ≤ c < 2 * q`, then `¬ q ^ 2 ∣ c!`. -/
lemma not_sq_dvd_factorial_of_lt_two_mul {q c : ℕ} (hq : q.Prime) (hqc : q ≤ c) (hc2q : c < 2 * q) :
    ¬ q ^ 2 ∣ Nat.factorial c := by
  intro hsq
  have hfact_eq : ∀ n, Nat.factorial n = ∏ i ∈ Finset.Icc 1 n, i := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ]
      have h1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.prod_insert (by simp), ih]
  have hmem : q ∈ Finset.Icc 1 c := Finset.mem_Icc.2 ⟨hq.pos, hqc⟩
  rw [hfact_eq c, ← Finset.mul_prod_erase (Finset.Icc 1 c) (fun i => i) hmem] at hsq
  have hq_dvd_rest : q ∣ ∏ i ∈ (Finset.Icc 1 c).erase q, i := by
    rw [sq] at hsq
    exact (Nat.mul_dvd_mul_iff_left hq.pos).1 hsq
  have hdvd_mem : ∀ s : Finset ℕ, q ∣ ∏ i ∈ s, i → ∃ i ∈ s, q ∣ i := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp at hs; exact absurd hs hq.ne_one
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha] at hs
      rcases hq.dvd_mul.1 hs with hqa | hqs
      · exact ⟨a, Finset.mem_insert_self a s, hqa⟩
      · obtain ⟨i, his, hqi⟩ := ih hqs
        exact ⟨i, Finset.mem_insert_of_mem his, hqi⟩
  obtain ⟨i, hi_mem, hi_dvd⟩ := hdvd_mem _ hq_dvd_rest
  simp only [Finset.mem_erase, Finset.mem_Icc] at hi_mem
  obtain ⟨hi_ne, _, hic⟩ := hi_mem
  obtain ⟨t, rfl⟩ := hi_dvd
  rcases Nat.lt_trichotomy t 1 with ht0 | rfl | ht2
  · have : t = 0 := by omega
    subst this; omega
  · exact hi_ne (by ring)
  · have : q * 2 ≤ q * t := Nat.mul_le_mul_left q ht2
    omega

/-- Bertrand's postulate obstruction: for `10 ≤ c`, `3 ≤ m`, `p` prime, no subgroup `H ≤ S_k ≀ S_d`
(`2 ≤ k, d`, `k * d = c`) can have `p ^ m ∣ c!` and `c! ∣ (k!^d * d!) * (2 * p^m)`. -/
lemma bertrand_imprimitive_dvd_prime {p m c k d : ℕ} (hp : p.Prime) (hm : 3 ≤ m)
    (hc : 10 ≤ c) (hk : 2 ≤ k) (hd : 2 ≤ d) (hkd : k * d = c)
    (hpm_dvd : p ^ m ∣ Nat.factorial c)
    (hdiv_fac : Nat.factorial c ∣ (Nat.factorial k ^ d * Nat.factorial d) * (2 * p ^ m)) :
    False := by
  have hc2_pos : c / 2 ≠ 0 := by omega
  obtain ⟨q, hq_prime, _, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul (c / 2) hc2_pos
  have hq_le_c : q ≤ c := by omega
  have hq_gt_half : c < 2 * q := by omega
  have hk_lt_q : k < q := by
    have : 2 * k ≤ d * k := Nat.mul_le_mul_right k hd
    rw [mul_comm d k, hkd] at this; omega
  have hd_lt_q : d < q := by
    have : 2 * d ≤ k * d := Nat.mul_le_mul_right d hk
    rw [hkd] at this; omega
  have hq_not_dvd_kd : ¬ q ∣ (Nat.factorial k ^ d * Nat.factorial d) := by
    rw [hq_prime.dvd_mul]
    rintro (h1 | h2)
    · have h1' := hq_prime.dvd_of_dvd_pow h1
      rw [hq_prime.dvd_factorial] at h1'; omega
    · rw [hq_prime.dvd_factorial] at h2; omega
  have hq_dvd_c : q ∣ Nat.factorial c := hq_prime.dvd_factorial.2 hq_le_c
  have hq_dvd_pm : q ∣ p ^ m := by
    have h1 := dvd_trans hq_dvd_c hdiv_fac
    rcases hq_prime.dvd_mul.1 h1 with hL | hR
    · exact absurd hL hq_not_dvd_kd
    · rcases hq_prime.dvd_mul.1 hR with h2 | hpm
      · have := Nat.le_of_dvd (by norm_num) h2; omega
      · exact hpm
  have hq_eq_p : q = p :=
    ((Nat.dvd_prime hp).1 (hq_prime.dvd_of_dvd_pow hq_dvd_pm)).resolve_left hq_prime.ne_one
  subst hq_eq_p
  have hp2_dvd : q ^ 2 ∣ Nat.factorial c :=
    dvd_trans (Nat.pow_dvd_pow q (by omega : 2 ≤ m)) hpm_dvd
  exact not_sq_dvd_factorial_of_lt_two_mul hq_prime hq_le_c hq_gt_half hp2_dvd

private lemma perm_conj_swap_pair {α : Type*} [DecidableEq α] (g : Perm α) (a b d : α) :
    g * (Equiv.swap a b * Equiv.swap a d) * g⁻¹ =
      Equiv.swap (g a) (g b) * Equiv.swap (g a) (g d) := by
  have h : g * (Equiv.swap a b * Equiv.swap a d) * g⁻¹ =
      (g * Equiv.swap a b * g⁻¹) * (g * Equiv.swap a d * g⁻¹) := by group
  rw [h, perm_conj_swap, perm_conj_swap]

/-- For `5 ≤ c`, every normal subgroup of `alternatingGroup (Fin c)` is `⊥` or `⊤`. -/
lemma alternatingGroup_normal_eq_bot_or_top {c : ℕ} (hc : 5 ≤ c)
    (N : Subgroup (alternatingGroup (Fin c))) [N.Normal] : N = ⊥ ∨ N = ⊤ :=
  alternatingGroup.normal_subgroup_eq_bot_or_eq_top (by simpa using hc)

end SharedGroupArith

/-! ### Section 8: `qTrim`/`qRemMonic`/`nfTrimDeg`/`ratTrim` specs and `F3.alt` structural predicates -/

section NFPolyTrimSpec

lemma coeff_listToPoly (l : List ℚ) (k : ℕ) : (listToPoly l).coeff k = l.getD k 0 := by
  induction l generalizing k with
  | nil => simp [listToPoly]
  | cons x xs ih => cases k with | zero => simp [listToPoly] | succ k => simp [listToPoly, ih]

lemma qTrim_idem (p : List ℚ) : qTrim (qTrim p) = qTrim p := by
  unfold qTrim
  cases h : p.reverse.dropWhile (· == 0) with
  | nil => simp [h]
  | cons a t =>
    simp only [List.reverse_reverse]
    have hnot : (a == (0 : ℚ)) = false := by
      have hm := @List.head?_dropWhile_not _ (· == (0 : ℚ)) p.reverse
      rw [h] at hm
      simpa using hm
    simp [List.dropWhile_cons, hnot]

lemma listToPoly_qTrim (p : List ℚ) : listToPoly (qTrim p) = listToPoly p := by
  have hrev : ∀ l : List ℚ, listToPoly (l.dropWhile (· == 0)).reverse = listToPoly l.reverse := by
    intro l; induction l with
    | nil => simp
    | cons a l ih =>
      by_cases ha : a = 0
      · subst ha; simp only [List.dropWhile_cons, beq_self_eq_true, ↓reduceIte, List.reverse_cons]
        rw [ih]; clear ih; induction l.reverse with
        | nil => simp [listToPoly]
        | cons x xs ihx => simp only [List.cons_append, listToPoly] at ihx ⊢; rw [ihx]
      · simp [List.dropWhile_cons, beq_false_of_ne ha]
  simpa [qTrim] using hrev p.reverse

lemma listToPoly_natDegree_le_length (p : List ℚ) : (listToPoly p).natDegree ≤ p.length := by
  induction p with
  | nil => simp [listToPoly]
  | cons a p ih =>
    simp only [listToPoly, List.length_cons]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_X]; omega)))

lemma qTrim_getLast_ne_zero (p : List ℚ) (h : qTrim p ≠ []) : (qTrim p).getLastD 0 ≠ 0 := by
  unfold qTrim at h ⊢
  cases hw : p.reverse.dropWhile (· == 0) with
  | nil => simp [hw] at h
  | cons a t =>
    have hnot : (a == (0 : ℚ)) = false := by
      have hm := @List.head?_dropWhile_not _ (· == (0 : ℚ)) p.reverse
      rw [hw] at hm
      simpa using hm
    have ha : a ≠ 0 := fun ha0 => by simp [ha0] at hnot
    have hlast : (a :: t).reverse.getLastD 0 = a := by
      rw [List.reverse_cons]; induction t.reverse with
      | nil => simp [List.getLastD] | cons b bs ihb => simp [List.getLastD, ihb]
    simpa [hlast] using ha

private lemma list_getD_last_eq {α : Type*} (d : α) (l : List α) :
    l.getD (l.length - 1) d = l.getLastD d := by
  induction l with
  | nil => simp [List.getLastD]
  | cons a xs ih =>
    cases xs with
    | nil => simp [List.getLastD]
    | cons b ys => simpa [List.getLastD] using ih

lemma qTrim_natDegree (p : List ℚ) (h : qTrim p ≠ []) :
    (listToPoly (qTrim p)).natDegree = (qTrim p).length - 1 := by
  set t := qTrim p
  have ht_pos : 0 < t.length := List.length_pos_of_ne_nil h
  have hcoeff_top : (listToPoly t).coeff (t.length - 1) ≠ 0 := by
    rw [coeff_listToPoly, list_getD_last_eq]; exact qTrim_getLast_ne_zero p h
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_)
    (Polynomial.le_natDegree_of_ne_zero hcoeff_top)
  rw [coeff_listToPoly, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

lemma qTrim_eq_nil_iff (p : List ℚ) : qTrim p = [] ↔ listToPoly p = 0 := by
  rw [← listToPoly_qTrim p]
  constructor
  · intro h; simp [h, listToPoly]
  · intro hp0; by_contra hne
    have hpos : 0 < (qTrim p).length := List.length_pos_of_ne_nil hne
    have hc : (listToPoly (qTrim p)).coeff ((qTrim p).length - 1) ≠ 0 := by
      rw [coeff_listToPoly, list_getD_last_eq]; exact qTrim_getLast_ne_zero p hne
    rw [hp0, Polynomial.coeff_zero] at hc; exact hc rfl

lemma listToPoly_qSubAt (a b : List ℚ) (shift : ℕ) (q : ℚ) :
    listToPoly (qSubAt a b shift q) = listToPoly a - C q * X ^ shift * listToPoly b := by
  ext k
  rw [Polynomial.coeff_sub, coeff_listToPoly, coeff_listToPoly]
  simp only [qSubAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range]
  have hc : (C q * X ^ shift * listToPoly b).coeff k =
      if shift ≤ k then q * b.getD (k - shift) 0 else 0 := by
    rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm (X ^ shift), Polynomial.coeff_mul_X_pow']
    split_ifs with h <;> simp [coeff_listToPoly, List.getD_eq_getElem?_getD]
  rw [hc]
  by_cases hk : k < max a.length (b.length + shift)
  · simp [hk]
  · simp only [qSubAt, List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega : a.length ≤ k)]
    simp only [Option.map_none, Option.getD_none]
    split_ifs with hs
    · simp only [List.getElem?_eq_none (by omega : b.length ≤ k - shift), Option.getD_none, mul_zero, sub_zero]
    · simp

lemma qRemMonic_mod_eq_zero (K : NFData) (hK : K.Valid) (c : List ℚ) :
    (qRemMonic c (qTrim ((fNF K.μ).map fun x => x.headD 0))).isEmpty = true ↔ eltVal K c = 0 := by
  set d := qTrim ((fNF K.μ).map fun x => x.headD 0)
  have hd_poly : listToPoly d = fQ K.μ := by
    rw [listToPoly_qTrim]; ext k
    rw [coeff_listToPoly, fNF, fQ, Polynomial.coeff_map, Int.coe_castRingHom]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range]
    by_cases hk : k < K.μ.natDegree + 1
    · simp [hk]
    · simp [hk, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : K.μ.natDegree < k)]
  have hd_mon : (fQ K.μ).Monic := hK.1.map (Int.castRingHom ℚ)
  have hd_irr : Irreducible (fQ K.μ) := irreducible_map_rat hK.1.isPrimitive hK.2.1
  have hd_ne0 : d ≠ [] := fun he => hd_mon.ne_zero (by rw [← hd_poly, he, listToPoly])
  have hd_trim : qTrim d = d := qTrim_idem _
  have hd_deg_eq : (fQ K.μ).natDegree = d.length - 1 := by
    rw [← hd_poly]; exact qTrim_natDegree _ hd_ne0
  have hd_len : 2 ≤ d.length := by have := hd_irr.natDegree_pos; omega
  have hgo_spec : ∀ (fuel : ℕ) (p : List ℚ), (qTrim p).length ≤ fuel →
      let r := qRemMonicGo d fuel p
      qTrim r = r ∧ r.length < d.length ∧ ∃ q : ℚ[X], listToPoly p = q * fQ K.μ + listToPoly r := by
    intro fuel; induction fuel with
    | zero =>
      intro p hp
      have hp0 : qTrim p = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hr0 : qRemMonicGo d 0 p = [] := by simp [qRemMonicGo, hp0]
      change qTrim (qRemMonicGo d 0 p) = qRemMonicGo d 0 p ∧ (qRemMonicGo d 0 p).length < d.length ∧ _
      rw [hr0]; refine ⟨by simp [qTrim], by simp; omega, 0, ?_⟩
      rw [← listToPoly_qTrim p, hp0]; simp [listToPoly]
    | succ fuel ih =>
      intro p hp; dsimp only [qRemMonicGo]; set cur := qTrim p
      have hcur_trim : qTrim cur = cur := qTrim_idem p
      by_cases hlt : cur.length < d.length
      · rw [if_pos hlt]; exact ⟨hcur_trim, hlt, 0, by rw [zero_mul, zero_add, ← listToPoly_qTrim]⟩
      · rw [if_neg hlt]
        set shift := cur.length - d.length; set lead := cur.getLastD 0; set nxt := qSubAt cur d shift lead
        have hnxt_len : (qTrim nxt).length < cur.length := by
          have hcur_ne : cur ≠ [] := fun he => by rw [he, List.length_nil] at hlt; omega
          have hsub := listToPoly_qSubAt cur d shift lead; rw [hd_poly] at hsub
          have hcoeff_ge : ∀ k : ℕ, cur.length - 1 ≤ k → (listToPoly nxt).coeff k = 0 := by
            intro k hk; rcases eq_or_lt_of_le hk with rfl | hk_gt
            · rw [hsub, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul,
                mul_comm (X ^ shift), Polynomial.coeff_mul_X_pow', if_pos (by omega : shift ≤ cur.length - 1)]
              have hdeg_sh : cur.length - 1 - shift = (fQ K.μ).natDegree := by omega
              rw [hdeg_sh, ← Polynomial.leadingCoeff, hd_mon.leadingCoeff, mul_one, coeff_listToPoly,
                list_getD_last_eq, sub_self]
            · rw [coeff_listToPoly, List.getD_eq_getElem?_getD, List.getElem?_eq_none]
              · rfl
              · simp [nxt, qSubAt]; omega
          by_cases hnxt0 : qTrim nxt = []
          · rw [hnxt0]; exact List.length_pos_of_ne_nil hcur_ne
          · have hnd := qTrim_natDegree nxt hnxt0; rw [listToPoly_qTrim] at hnd
            have hlt_deg : (listToPoly nxt).natDegree < cur.length - 1 := by
              by_contra hge; have h0 := hcoeff_ge _ (Nat.not_lt.1 hge)
              have hne_z : listToPoly nxt ≠ 0 := fun h0' => hnxt0 ((qTrim_eq_nil_iff nxt).2 h0')
              exact Polynomial.leadingCoeff_ne_zero.2 hne_z (by rw [Polynomial.leadingCoeff]; exact h0)
            omega
        obtain ⟨hr1, hr2, q', hq'⟩ := ih nxt (by omega)
        refine ⟨hr1, hr2, q' + C lead * X ^ shift, ?_⟩
        have hsub := listToPoly_qSubAt cur d shift lead; rw [hd_poly] at hsub
        rw [← listToPoly_qTrim p]; change listToPoly cur = _
        have h1 : listToPoly cur = C lead * X ^ shift * fQ K.μ + listToPoly nxt := by rw [hsub]; ring
        rw [h1, hq']; ring
  have hrem_spec : ∃ q : ℚ[X], (qRemMonic c d).length < d.length ∧ qTrim (qRemMonic c d) = qRemMonic c d ∧
      listToPoly c = q * fQ K.μ + listToPoly (qRemMonic c d) := by
    simp only [qRemMonic, hd_trim, show ¬ d.length ≤ 1 by omega, ↓reduceIte]
    have hle : (qTrim (qTrim c)).length ≤ c.length + 1 := by
      have hsuf : c.reverse.dropWhile (· == 0) <:+ c.reverse := List.dropWhile_suffix (p := fun x : ℚ => x == 0)
      rw [qTrim_idem, qTrim, List.length_reverse]; exact hsuf.length_le.trans (by simp)
    obtain ⟨hr1, hr2, q, hq⟩ := hgo_spec (c.length + 1) (qTrim c) hle
    exact ⟨q, hr2, hr1, by rwa [listToPoly_qTrim] at hq⟩
  obtain ⟨q, hrlen, hrtrim, hq⟩ := hrem_spec
  set r := qRemMonic c d
  have heq_iff : (r.isEmpty = true) ↔ (fQ K.μ ∣ listToPoly c) := by
    rw [List.isEmpty_iff, ← hrtrim, qTrim_eq_nil_iff]; constructor
    · intro hr0; rw [hq, hr0, add_zero]; exact ⟨q, mul_comm _ _⟩
    · rintro ⟨m, hm⟩
      have hrd : listToPoly r = (m - q) * fQ K.μ := by
        calc listToPoly r = listToPoly c - q * fQ K.μ := eq_sub_of_add_eq' hq.symm
          _ = fQ K.μ * m - q * fQ K.μ := by rw [hm]
          _ = (m - q) * fQ K.μ := by ring
      by_contra hr0; have hne_r : r ≠ [] := fun h => hr0 (by simp [h, listToPoly])
      have hmq0 : m - q ≠ 0 := fun h => hr0 (by rw [hrd, h, zero_mul])
      have hdeg_r : (listToPoly r).natDegree = (m - q).natDegree + (fQ K.μ).natDegree := by
        rw [hrd, Polynomial.natDegree_mul hmq0 hd_mon.ne_zero]
      have := qTrim_natDegree r (by rw [hrtrim]; exact hne_r); rw [hrtrim] at this; omega
  rw [heq_iff]
  have hgen_root : aeval K.gen (fQ K.μ) = 0 := (mem_rootSet_of_ne (fQ_ne_zero hK.1.ne_zero)).1 (K.gen_isRoot hK)
  have hmin : minpoly ℚ K.gen = fQ K.μ := (minpoly.eq_of_irreducible_of_monic hd_irr hgen_root hd_mon).symm
  rw [eltVal, ← minpoly.dvd_iff, hmin]

lemma nfTrimDeg_eq (K : NFData) (hK : K.Valid) (h : NFPoly) (hmon : (h.toK K).Monic) :
    nfTrimDeg K.μ h = (h.toK K).natDegree := by
  unfold nfTrimDeg
  set d := qTrim ((List.range (K.μ.natDegree + 1)).map fun k => ((K.μ.coeff k : ℤ) : ℚ))
  have hd_eq : d = qTrim ((fNF K.μ).map fun x => x.headD 0) := by dsimp [d, fNF]; congr 1; rw [List.map_map]; rfl
  set p := h.reverse.dropWhile fun c => (qRemMonic c d).isEmpty
  have hcoeff_iff : ∀ k, (h.toK K).coeff k = 0 ↔ (qRemMonic (h.getD k []) d).isEmpty = true := by
    intro k
    have hc : ((h.toK K).coeff k : ℂ) = if k < h.length then eltVal K (h.getD k []) else 0 := by
      have h1 := coeff_NFPoly_toC K h k; rw [← NFPoly.map_toK, Polynomial.coeff_map] at h1; exact h1
    by_cases hk : k < h.length
    · simp only [hk, ↓reduceIte] at hc
      have h0 : (h.toK K).coeff k = 0 ↔ eltVal K (h.getD k []) = 0 := by
        constructor
        · intro hck; rw [hck, ZeroMemClass.coe_zero] at hc; exact hc.symm
        · intro hev; rw [hev] at hc; exact Subtype.ext (by simpa using hc)
      rw [h0, hd_eq, qRemMonic_mod_eq_zero K hK]
    · have hc0 : (h.toK K).coeff k = 0 := by apply Subtype.ext; simp only [ZeroMemClass.coe_zero]; rw [hc, if_neg hk]
      have hnil : h.getD k [] = [] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.1 hk)]; rfl
      rw [hc0, hnil, hd_eq, qRemMonic_mod_eq_zero K hK]; simp [eltVal, listToPoly]
  have hp_ne : p.reverse ≠ [] := fun hnil => hmon.ne_zero (by
    have hp0 : p = [] := by simpa using congrArg List.reverse hnil
    have hall : ∀ c ∈ h.reverse, (qRemMonic c d).isEmpty = true := fun c hc => List.dropWhile_eq_nil_iff.1 hp0 c hc
    refine Polynomial.ext_iff.2 fun k => ?_; rw [Polynomial.coeff_zero]; by_cases hk : k < h.length
    · have hget : h.getD k [] = h[k] := by simp [List.getD_eq_getElem?_getD, hk]
      rw [hcoeff_iff k, hget]; exact hall _ (List.mem_reverse.2 (List.getElem_mem hk))
    · have hnil' : h.getD k [] = [] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.1 hk)]; rfl
      rw [hcoeff_iff k, hnil', hd_eq, qRemMonic_mod_eq_zero K hK]; simp [eltVal, listToPoly])
  have htop_ne : (h.toK K).coeff (p.reverse.length - 1) ≠ 0 := by
    intro h0
    obtain ⟨a, t, hpt⟩ : ∃ a t, p = a :: t := by cases hp : p with | nil => exact absurd (by simp [hp]) hp_ne | cons a t => exact ⟨a, t, rfl⟩
    have hnot : (qRemMonic a d).isEmpty = false := by
      have hm := @List.head?_dropWhile_not _ (fun c => (qRemMonic c d).isEmpty) h.reverse
      dsimp only [p] at hpt; rw [hpt] at hm; simpa using hm
    have hsuf : p <:+ h.reverse := List.dropWhile_suffix (p := fun c => (qRemMonic c d).isEmpty)
    obtain ⟨pref, hpref⟩ := hsuf; rw [hpt] at hpref; have heq := congrArg List.reverse hpref
    simp only [List.reverse_append, List.reverse_cons, List.reverse_reverse] at heq
    have hget : h.getD t.length [] = a := by
      rw [← heq, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp),
        List.getElem?_append_right (by simp), List.length_reverse, Nat.sub_self]; rfl
    have hpr_len : p.reverse.length = t.length + 1 := by simp [hpt]
    rw [hcoeff_iff, show p.reverse.length - 1 = t.length by omega, hget] at h0; simp [h0] at hnot
  have hge_zero : ∀ k, p.reverse.length ≤ k → (h.toK K).coeff k = 0 := by
    intro k hk; by_cases hkh : k < h.length
    · rw [hcoeff_iff]
      have hsuf : p <:+ h.reverse := List.dropWhile_suffix (p := fun c => (qRemMonic c d).isEmpty)
      obtain ⟨pref, hpref⟩ := hsuf
      have htw : h.reverse.takeWhile (fun c => (qRemMonic c d).isEmpty) ++ p = h.reverse :=
        @List.takeWhile_append_dropWhile _ (fun c => (qRemMonic c d).isEmpty) h.reverse
      have htake : pref = h.reverse.takeWhile (fun c => (qRemMonic c d).isEmpty) :=
        List.append_cancel_right (hpref.trans htw.symm)
      have heq := congrArg List.reverse hpref; rw [List.reverse_append, List.reverse_reverse] at heq
      have hlen_pr : h.length = p.length + pref.length := by
        have := congrArg List.length heq; simp only [List.length_append, List.length_reverse] at this; exact this.symm
      have hk' : p.length ≤ k := by simpa only [List.length_reverse] using hk
      have hget : h.getD k [] = pref.reverse[k - p.length]'(by rw [List.length_reverse]; omega) := by
        rw [List.getD_eq_getElem?_getD]; conv_lhs => rw [← heq]
        rw [List.getElem?_append_right (by simp; omega), List.length_reverse,
          List.getElem?_eq_getElem (by rw [List.length_reverse]; omega)]; rfl
      rw [hget]
      have hmem_pr : pref.reverse[k - p.length]'(by rw [List.length_reverse]; omega) ∈ pref.reverse := List.getElem_mem _
      have hmem_tw : pref.reverse[k - p.length]'(by rw [List.length_reverse]; omega) ∈
          h.reverse.takeWhile (fun c => (qRemMonic c d).isEmpty) := by rw [← htake]; exact List.mem_reverse.1 hmem_pr
      exact @List.mem_takeWhile_imp _ (fun c => (qRemMonic c d).isEmpty) _ _ hmem_tw
    · have hnil : h.getD k [] = [] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.1 hkh)]; rfl
      rw [hcoeff_iff, hnil, hd_eq, qRemMonic_mod_eq_zero K hK]; simp [eltVal, listToPoly]
  exact (le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => hge_zero k (by omega))
    (Polynomial.le_natDegree_of_ne_zero htop_ne)).symm

lemma ratTrim_spec (h : NFPoly) (hmon : (h.toK ratNF).Monic) :
    (ratTrim h).length - 1 = (h.toK ratNF).natDegree ∧ (ratTrim h).getLastD 0 = 1 ∧
    ((ratTrim h).all (·.den == 1) = true →
      (intPoly ((ratTrim h).map (·.num))).map (Int.castRingHom ℚ) = listToPoly (ratTrim h)) := by
  have hpoly : (h.toK ratNF).map (algebraMap ratNF.field ℂ) = (listToPoly (ratTrim h)).map (algebraMap ℚ ℂ) := by
    rw [NFPoly.map_toK]; dsimp only [ratTrim]; rw [listToPoly_qTrim]; ext k
    rw [coeff_NFPoly_toC, Polynomial.coeff_map, coeff_listToPoly]
    by_cases hk : k < h.length
    · simp only [hk, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk,
        Option.getD_some, eltVal, ratNF_gen]
      cases h[k] <;> simp [listToPoly]
    · simp only [hk, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_none (Nat.not_lt.1 hk)]; simp
  have hdeg_rat : (listToPoly (ratTrim h)).natDegree = (h.toK ratNF).natDegree := by
    have h1 := Polynomial.natDegree_map_eq_of_injective (algebraMap ratNF.field ℂ).injective (h.toK ratNF)
    have h2 := Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective (listToPoly (ratTrim h))
    rw [hpoly, h2] at h1; exact h1
  have hne : ratTrim h ≠ [] := fun he => hmon.ne_zero (by
    have h0 := hpoly; rw [he, listToPoly, Polynomial.map_zero] at h0
    exact (Polynomial.map_eq_zero_iff (algebraMap ratNF.field ℂ).injective).1 h0)
  have hlen : (ratTrim h).length - 1 = (h.toK ratNF).natDegree := by
    rw [← hdeg_rat]
    have hne' : qTrim (h.map fun c => c.headD 0) ≠ [] := hne
    exact (qTrim_natDegree _ hne').symm
  have hlead_1 : (ratTrim h).getLastD 0 = 1 := by
    have hmQ : (listToPoly (ratTrim h)).Monic :=
      Polynomial.monic_map_iff.1 (hpoly ▸ hmon.map _)
    rw [← list_getD_last_eq, ← coeff_listToPoly, hlen, ← hdeg_rat]; exact hmQ.leadingCoeff
  refine ⟨hlen, hlead_1, fun hden => ?_⟩
  ext k; rw [Polynomial.coeff_map, coeff_intPoly, coeff_listToPoly, Int.coe_castRingHom]
  by_cases hk : k < (ratTrim h).length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk, Option.getD_some]
    exact Rat.intCast_num_of_den_eq_one (by simpa using List.all_eq_true.1 hden _ (List.getElem_mem hk))
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (Nat.not_lt.1 hk),
      Option.getD_none]; simp

end NFPolyTrimSpec

/-! ### Section 9: `F3.alt` structural predicates, `DeletedPermModule` endomorphisms, and order bounds -/

noncomputable section F3AltStructure

open Finset

/-- Parameterized `F3.alt` structural predicate (`f_ext = 1`, `DeletedPermModule (ZMod p) c`). -/
def IsInF3AltParams (p m a b c : ℕ) [Fact p.Prime] (G₀ : Subgroup (Perm (Fin m → ZMod p))) : Prop :=
  3 ≤ a ∧ 1 ≤ b ∧ a * b = m ∧ 5 ≤ c ∧ ((¬ p ∣ c ∧ a = c - 1) ∨ (p ∣ c ∧ a = c - 2)) ∧
  ∃ (A B : Type) (_ : AddCommGroup A) (_ : Module (ZMod p) A) (_ : AddCommGroup B) (_ : Module (ZMod p) B)
    (ι : (Fin m → ZMod p) ≃+ TensorProduct (ZMod p) A B),
    Module.finrank (ZMod p) A = a ∧ Module.finrank (ZMod p) B = b ∧
    let G' := G₀.map (permCongrHom ι.toEquiv).toMonoidHom
    G' ≤ GammaL (ZMod p) (TensorProduct (ZMod p) A B) ∧
    ∃ (X : Subgroup (Perm A)) (Xtilde : Subgroup (Perm (TensorProduct (ZMod p) A B))),
      Xtilde ≤ G' ∧ (Xtilde.subgroupOf G').Normal ∧
      (∃ ψ : X →* Xtilde, Function.Bijective ψ ∧
        ∀ (g : X) (u : A) (w : B), (ψ g : Perm _) (u ⊗ₜ[ZMod p] w) = ((g : Perm A) u) ⊗ₜ[ZMod p] w) ∧
      ∃ (φ : X ≃* alternatingGroup (Fin c)) (eA : A ≃ₗ[ZMod p] DeletedPermModule (ZMod p) c),
        ∀ (g : X) (u : A), eA ((g : Perm A) u) = deletedPermLinear (ZMod p) c (φ g : Perm (Fin c)) (eA u)

/-- Affine `F3.alt` subfamily (`b = 1`, `n^8 < |G|`). -/
def IsF3AltGalB1 (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  f.natDegree ^ 8 < Nat.card (GalLab f ℓ) ∧
  ∃ (p a c : ℕ) (_ : Fact p.Prime) (_ : f.natDegree = p ^ a) (hpos : 0 < f.natDegree),
    ∃ (ψ : Fin f.natDegree ≃ (Fin a → ZMod p)), ψ ⟨0, hpos⟩ = 0 ∧
      (∀ v : Fin a → ZMod p, (Equiv.permCongr ψ).symm (Equiv.addLeft v) ∈ GalLab f ℓ) ∧
      IsInF3AltParams p a a 1 c (((GalLab f ℓ).map (permCongrHom ψ).toMonoidHom) ⊓
        MulAction.stabilizer (Perm (Fin a → ZMod p)) (0 : Fin a → ZMod p))

/-- Affine `F3.alt` subfamily (`2 ≤ b ≤ a`, `n^8 < |G|`). -/
def IsF3AltGalBGe2 (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  f.natDegree ^ 8 < Nat.card (GalLab f ℓ) ∧
  ∃ (p a b c : ℕ) (_ : Fact p.Prime) (_ : f.natDegree = p ^ (a * b)),
    2 ≤ b ∧ b ≤ a ∧ ∃ (hpos : 0 < f.natDegree)
    (ψ : Fin f.natDegree ≃ (Fin (a * b) → ZMod p)), ψ ⟨0, hpos⟩ = 0 ∧
      (∀ v : Fin (a * b) → ZMod p, (Equiv.permCongr ψ).symm (Equiv.addLeft v) ∈ GalLab f ℓ) ∧
      IsInF3AltParams p (a * b) a b c (((GalLab f ℓ).map (permCongrHom ψ).toMonoidHom) ⊓
        MulAction.stabilizer (Perm (Fin (a * b) → ZMod p)) (0 : Fin (a * b) → ZMod p))

/-- Canonical generator `mkQ (e_i - e_j)` of `DeletedPermModule (ZMod p) c`. -/
def delBasisElt (p c : ℕ) [Fact p.Prime] (i j : Fin c) : DeletedPermModule (ZMod p) c :=
  Submodule.Quotient.mk ⟨fun k => (if k = i then (1 : ZMod p) else 0) - if k = j then 1 else 0, by
    change ∑ k : Fin c, ((if k = i then (1 : ZMod p) else 0) - if k = j then 1 else 0) = 0
    simp [Finset.sum_sub_distrib]⟩

lemma deletedPermLinear_delBasisElt {p c : ℕ} [Fact p.Prime] (σ : Perm (Fin c)) (i j : Fin c) :
    deletedPermLinear (ZMod p) c σ (delBasisElt p c i j) = delBasisElt p c (σ i) (σ j) := by
  dsimp only [delBasisElt, deletedPermLinear]; change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq, Submodule.mem_comap]; convert Submodule.zero_mem _; ext k
  change (if σ⁻¹ k = i then (1 : ZMod p) else 0) - (if σ⁻¹ k = j then 1 else 0) -
    ((if k = σ i then 1 else 0) - (if k = σ j then 1 else 0)) = 0
  simp [Equiv.symm_apply_eq]

lemma delBasisElt_span {p c : ℕ} [Fact p.Prime] (hc : 1 ≤ c) :
    Submodule.span (ZMod p) {delBasisElt p c i j | (i : Fin c) (j : Fin c)} = ⊤ := by
  rw [eq_top_iff]; rintro ⟨v, hv⟩ _
  change ∑ k : Fin c, v k = 0 at hv; let i0 : Fin c := ⟨0, hc⟩
  have hsum : (⟨v, hv⟩ : sumZeroSubmodule (ZMod p) c) =
      ∑ j : Fin c, v j • ⟨fun k => (if k = j then (1 : ZMod p) else 0) - if k = i0 then 1 else 0, by simp [sumZeroSubmodule]⟩ := by
    rw [Subtype.ext_iff]; funext k
    change v k = (∑ j : Fin c, v j • (⟨fun k => (if k = j then (1 : ZMod p) else 0) - if k = i0 then 1 else 0, _⟩ :
      sumZeroSubmodule (ZMod p) c)).1 k
    rw [Submodule.coe_sum, Finset.sum_apply]
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mul_sub, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq Finset.univ k v, ite_eq_left (Finset.mem_univ k)]
    have hconst : (∑ x : Fin c, if k = i0 then v x else 0) = 0 := by by_cases h : k = i0 <;> simp [h, hv]
    rw [hconst, sub_zero]
  have hq : Submodule.Quotient.mk (⟨v, hv⟩ : sumZeroSubmodule (ZMod p) c) = ∑ j : Fin c, v j • delBasisElt p c j i0 := by
    change Submodule.mkQ _ (⟨v, hv⟩ : sumZeroSubmodule (ZMod p) c) = _
    rw [hsum, map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl
  change Submodule.Quotient.mk (⟨v, hv⟩ : sumZeroSubmodule (ZMod p) c) ∈ _
  rw [hq]; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, i0, rfl⟩)

/-- Any `A_c`-equivariant linear map on `DeletedPermModule (ZMod p) c` (`5 ≤ c`) is scalar. -/
lemma deletedPerm_end_eq_smul {p c : ℕ} [Fact p.Prime] (hc : 5 ≤ c)
    (T : DeletedPermModule (ZMod p) c →ₗ[ZMod p] DeletedPermModule (ZMod p) c)
    (hcomm : ∀ σ ∈ alternatingGroup (Fin c), ∀ v,
      T (deletedPermLinear (ZMod p) c σ v) = deletedPermLinear (ZMod p) c σ (T v)) :
    ∃ r : ZMod p, ∀ v, T v = r • v := by
  classical
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let i0 : Fin c := ⟨0, by omega⟩; let i1 : Fin c := ⟨1, by omega⟩; let i2 : Fin c := ⟨2, by omega⟩; let i3 : Fin c := ⟨3, by omega⟩; let i4 : Fin c := ⟨4, by omega⟩
  have hne_fin : ∀ {x y : ℕ} (hx : x < c) (hy : y < c), x ≠ y → (⟨x, hx⟩ : Fin c) ≠ ⟨y, hy⟩ := fun _ _ h e => h (congrArg Fin.val e)
  have h01 : i0 ≠ i1 := hne_fin _ _ (by omega); have h02 : i0 ≠ i2 := hne_fin _ _ (by omega); have h03 : i0 ≠ i3 := hne_fin _ _ (by omega); have h04 : i0 ≠ i4 := hne_fin _ _ (by omega)
  have h12 : i1 ≠ i2 := hne_fin _ _ (by omega); have h13 : i1 ≠ i3 := hne_fin _ _ (by omega); have h14 : i1 ≠ i4 := hne_fin _ _ (by omega)
  have h23 : i2 ≠ i3 := hne_fin _ _ (by omega); have h24 : i2 ≠ i4 := hne_fin _ _ (by omega); have h34 : i3 ≠ i4 := hne_fin _ _ (by omega)
  obtain ⟨⟨w, hw⟩, hTw⟩ := Quotient.exists_rep (T (delBasisElt p c i0 i1)); change ∑ k : Fin c, w k = 0 at hw
  let w0 : sumZeroSubmodule (ZMod p) c := ⟨w, hw⟩; have hTw' : T (delBasisElt p c i0 i1) = Submodule.Quotient.mk w0 := hTw.symm
  have hw_const : ∀ k : Fin c, 2 ≤ k.1 → w k = w i2 := by
    intro k hk; by_cases hk2 : k = i2; · subst hk2; rfl
    have hk2_val : k.1 ≠ 2 := fun h => hk2 (Fin.ext h)
    obtain ⟨m, hm0, hm1, hm2, hmk⟩ : ∃ m : Fin c, m ≠ i0 ∧ m ≠ i1 ∧ m ≠ i2 ∧ m ≠ k := by
      rcases (by omega : k.1 = 3 ∨ 4 ≤ k.1) with hk3 | hk4
      · exact ⟨i4, h04.symm, h14.symm, h24.symm, fun h => by have := congrArg Fin.val h; simp [i4] at this; omega⟩
      · exact ⟨i3, h03.symm, h13.symm, h23.symm, fun h => by have := congrArg Fin.val h; simp [i3] at this; omega⟩
    let σ : Perm (Fin c) := Equiv.swap i2 m * Equiv.swap i2 k
    have hσ_alt : σ ∈ alternatingGroup (Fin c) := by
      rw [Equiv.Perm.mem_alternatingGroup]; simp [σ, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (Ne.symm hk2), Equiv.Perm.sign_swap (Ne.symm hm2)]
    have hσ0 : σ i0 = i0 := by
      have hi0k : i0 ≠ k := fun h => by have := congrArg Fin.val h; simp [i0] at this; omega
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h02 hi0k, Equiv.swap_apply_of_ne_of_ne h02 hm0.symm]
    have hσ1 : σ i1 = i1 := by
      have hi1k : i1 ≠ k := fun h => by have := congrArg Fin.val h; simp [i1] at this; omega
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h12 hi1k, Equiv.swap_apply_of_ne_of_ne h12 hm1.symm]
    have hTfix : deletedPermLinear (ZMod p) c σ (Submodule.Quotient.mk w0) = Submodule.Quotient.mk w0 := by
      rw [← hTw', ← hcomm σ hσ_alt, deletedPermLinear_delBasisElt, hσ0, hσ1]
    have hq : Submodule.Quotient.mk (sumZeroPermLinear (ZMod p) c σ w0) = Submodule.Quotient.mk w0 := hTfix
    rw [Submodule.Quotient.eq, Submodule.mem_comap] at hq; obtain ⟨μ, hμ⟩ := hq
    have h0 := congrFun hμ i0; have hk_eq := congrFun hμ k
    simp only [Submodule.coe_sub, Submodule.coe_subtype, Pi.sub_apply] at h0 hk_eq
    have hσinv0 : σ⁻¹ i0 = i0 := Equiv.Perm.inv_eq_iff_eq.2 hσ0.symm
    have hσinvk : σ⁻¹ k = i2 := by
      rw [Equiv.Perm.inv_eq_iff_eq]; symm; change σ i2 = k
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hk2 hmk.symm]
    change w (σ⁻¹ i0) - w i0 = μ at h0; change w (σ⁻¹ k) - w k = μ at hk_eq
    rw [hσinv0, sub_self] at h0; rw [← h0, hσinvk, sub_eq_zero] at hk_eq; exact hk_eq.symm
  let τ : Perm (Fin c) := Equiv.swap i0 i1 * Equiv.swap i2 i3
  have hτ_alt : τ ∈ alternatingGroup (Fin c) := by
    rw [Equiv.Perm.mem_alternatingGroup]; simp [τ, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h23]
  have hτ0 : τ i0 = i1 := by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h02 h03, Equiv.swap_apply_left]
  have hτ1 : τ i1 = i0 := by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h12 h13, Equiv.swap_apply_right]
  have hτ4 : τ i4 = i4 := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h24.symm h34.symm, Equiv.swap_apply_of_ne_of_ne h04.symm h14.symm]
  have hτ_neg : deletedPermLinear (ZMod p) c τ (delBasisElt p c i0 i1) = -delBasisElt p c i0 i1 := by
    rw [deletedPermLinear_delBasisElt, hτ0, hτ1, delBasisElt, delBasisElt, ← Submodule.Quotient.mk_neg, Submodule.Quotient.eq, Submodule.mem_comap]
    convert Submodule.zero_mem _; ext k; change (if k = i1 then (1 : ZMod p) else 0) - (if k = i0 then 1 else 0) - (-((if k = i0 then 1 else 0) - (if k = i1 then 1 else 0))) = 0; ring
  have hTτ : (Submodule.Quotient.mk (sumZeroPermLinear (ZMod p) c τ w0) : DeletedPermModule (ZMod p) c) = Submodule.Quotient.mk (-w0) := by
    change deletedPermLinear (ZMod p) c τ (Submodule.Quotient.mk w0) = -Submodule.Quotient.mk w0
    rw [← hTw', ← hcomm τ hτ_alt, hτ_neg, map_neg]
  rw [Submodule.Quotient.eq, Submodule.mem_comap] at hTτ
  obtain ⟨ν, hν⟩ := hTτ
  have hν0 := congrFun hν i0; have hν4 := congrFun hν i4
  simp only [Submodule.coe_subtype, sub_neg_eq_add] at hν0 hν4
  change w (τ⁻¹ i0) + w i0 = ν at hν0; change w (τ⁻¹ i4) + w i4 = ν at hν4
  rw [Equiv.Perm.inv_eq_iff_eq.2 hτ1.symm] at hν0
  rw [Equiv.Perm.inv_eq_iff_eq.2 hτ4.symm, hw_const i4 (by simp [i4])] at hν4
  refine ⟨w i0 - w i2, fun v => ?_⟩
  have hT01 : T (delBasisElt p c i0 i1) = (w i0 - w i2) • delBasisElt p c i0 i1 := by
    rw [hTw', delBasisElt, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.mem_comap]; refine ⟨w i2, ?_⟩
    ext k; simp only [Submodule.coe_sub, SetLike.val_smul, Submodule.coe_subtype, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    change w k - (w i0 - w i2) * ((if k = i0 then (1 : ZMod p) else 0) - if k = i1 then 1 else 0) = w i2
    rcases Nat.lt_trichotomy k.1 1 with hk0 | hk1 | hk2
    · have : k = i0 := Fin.ext (by change k.1 = 0; omega); subst this
      rw [if_pos rfl, if_neg h01]; ring
    · have : k = i1 := Fin.ext hk1; subst this
      have hw01 : w i0 - w i2 = -(w i1 - w i2) := by
        have hsum01 : w i0 + w i1 = w i2 + w i2 := by rw [add_comm (w i0) (w i1), hν0, hν4]
        linear_combination hsum01
      rw [if_neg h01.symm, if_pos rfl]; linear_combination hw01
    · have hk0 : k ≠ i0 := fun h => by subst h; simp [i0] at hk2
      have hk1 : k ≠ i1 := fun h => by subst h; simp [i1] at hk2
      rw [hw_const k hk2]; simp [hk0, hk1]
  have hTall : ∀ i j : Fin c, T (delBasisElt p c i j) = (w i0 - w i2) • delBasisElt p c i j := by
    intro i j; by_cases hij : i = j
    · subst hij; have h0 : delBasisElt p c i i = 0 := by
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk 0
        rw [Submodule.Quotient.eq, Submodule.mem_comap]; convert Submodule.zero_mem _; ext k; simp
      rw [h0, map_zero, smul_zero]
    · obtain ⟨σ, hσ, hsi, hsj⟩ := alternatingGroup_two_trans (by omega) i0 i1 i j (by simp [Fin.ext_iff, i0, i1]) hij
      have := hcomm σ hσ (delBasisElt p c i0 i1)
      rwa [deletedPermLinear_delBasisElt, hsi, hsj, hT01, map_smul, deletedPermLinear_delBasisElt, hsi, hsj] at this
  have hv_mem : v ∈ Submodule.span (ZMod p) {delBasisElt p c i j | (i : Fin c) (j : Fin c)} := by rw [delBasisElt_span (by omega)]; trivial
  induction hv_mem using Submodule.span_induction with
  | mem x hx => obtain ⟨i, j, rfl⟩ := hx; exact hTall i j
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add, smul_add, ihx, ihy]
  | smul c₁ x _ ihx => rw [map_smul, ihx, smul_comm]

/-- Upper bound `Nat.card G ≤ p ^ (a * b) * ((c!)^2 * p ^ (b^2))` for any `IsInF3AltParams` group. -/
lemma card_gal_le_of_f3AltParams {p m a b c : ℕ} [Fact p.Prime] {G : Subgroup (Perm (Fin m → ZMod p))}
    (hAlt : IsInF3AltParams p m a b c (G ⊓ MulAction.stabilizer (Perm (Fin m → ZMod p)) (0 : Fin m → ZMod p))) :
    Nat.card G ≤ p ^ (a * b) * (Nat.factorial c ^ 2 * p ^ (b ^ 2)) := by
  classical
  obtain ⟨ha3, hb1, rfl, hc5, _, A, B, _, _, _, _, ι, hfinA, hfinB, hGL, X, Xtilde,
    hXt_le, hXt_norm, ⟨ψ, hψ_bij, hψ_act⟩, ⟨φ_X, eA, heA⟩⟩ := hAlt
  set G₀ := G ⊓ MulAction.stabilizer (Perm (Fin (a * b) → ZMod p)) (0 : Fin (a * b) → ZMod p)
  have hcard_G : Nat.card G ≤ p ^ (a * b) * Nat.card G₀ := by
    have hsub_eq : G₀.subgroupOf G = MulAction.stabilizer G (0 : Fin (a * b) → ZMod p) := by
      ext g; simp [G₀, MulAction.mem_stabilizer_iff]
    have hidx : (G₀.subgroupOf G).index ≤ p ^ (a * b) := by
      let _ : Fintype (MulAction.orbit G (0 : Fin (a * b) → ZMod p)) := Fintype.ofFinite _
      have hcard_orb : Nat.card (MulAction.orbit G (0 : Fin (a * b) → ZMod p)) ≤ Fintype.card (Fin (a * b) → ZMod p) := by
        rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      have hfin_orb : Fintype.card (Fin (a * b) → ZMod p) = p ^ (a * b) := by simp [Fintype.card_pi, ZMod.card]
      rw [hsub_eq, MulAction.index_stabilizer]; exact hcard_orb.trans (le_of_eq hfin_orb)
    have hcard_sub : Nat.card (G₀.subgroupOf G) = Nat.card G₀ :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
    calc Nat.card G = (G₀.subgroupOf G).index * Nat.card (G₀.subgroupOf G) := (Subgroup.index_mul_card _).symm
      _ = (G₀.subgroupOf G).index * Nat.card G₀ := by rw [hcard_sub]
      _ ≤ p ^ (a * b) * Nat.card G₀ := Nat.mul_le_mul_right _ hidx
  have hcard_G0 : Nat.card G₀ ≤ Nat.factorial c ^ 2 * p ^ (b ^ 2) := by
    set G' := G₀.map (permCongrHom ι.toEquiv).toMonoidHom
    have hG'_card : Nat.card G' = Nat.card G₀ :=
      Subgroup.card_map_of_injective (K := G₀) (permCongrHom ι.toEquiv).injective
    rw [← hG'_card]
    obtain ⟨s, t, hst⟩ := alternatingGroup_two_gen hc5
    let χ : G' →* MulAut Xtilde :=
      { toFun := fun g =>
          { toFun := fun x => ⟨g.1 * x.1 * g.1⁻¹, by simpa [Subgroup.mem_subgroupOf] using hXt_norm.conj_mem (n := ⟨x.1, hXt_le x.2⟩) x.2 g⟩
            invFun := fun x => ⟨g.1⁻¹ * x.1 * g.1, by simpa [Subgroup.mem_subgroupOf] using hXt_norm.conj_mem (n := ⟨x.1, hXt_le x.2⟩) x.2 g⁻¹⟩
            left_inv := fun x => by ext; group
            right_inv := fun x => by ext; group
            map_mul' := fun x y => by ext v; simp [mul_assoc] }
        map_one' := by ext x; simp
        map_mul' := fun g₁ g₂ => by ext x; simp [mul_assoc] }
    have hχ_inj_aut : Function.Injective fun α : MulAut Xtilde => (α (ψ (φ_X.symm s)), α (ψ (φ_X.symm t))) := by
      intro α₁ α₂ h12; refine MulEquiv.ext fun x => ?_
      let e_iso : alternatingGroup (Fin c) ≃* Xtilde := MulEquiv.ofBijective (ψ.comp φ_X.symm.toMonoidHom) (hψ_bij.comp φ_X.symm.bijective)
      have hgen : Subgroup.closure {ψ (φ_X.symm s), ψ (φ_X.symm t)} = ⊤ := by
        calc Subgroup.closure {ψ (φ_X.symm s), ψ (φ_X.symm t)} = (Subgroup.closure {s, t}).map e_iso.toMonoidHom := by rw [MonoidHom.map_closure, Set.image_pair]; rfl
          _ = ⊤ := by rw [hst, Subgroup.map_top_of_surjective _ e_iso.surjective]
      have hx_mem : x ∈ Subgroup.closure {ψ (φ_X.symm s), ψ (φ_X.symm t)} := by rw [hgen]; exact Subgroup.mem_top x
      induction hx_mem using Subgroup.closure_induction with
      | mem z hz => rcases hz with rfl | rfl <;> [exact congrArg Prod.fst h12; exact congrArg Prod.snd h12]
      | one => simp | mul _ _ _ _ iha ihb => simp only [map_mul]; rw [iha, ihb] | inv _ _ iha => simp only [map_inv]; rw [iha]
    have hcard_range : Nat.card χ.range ≤ Nat.factorial c ^ 2 := by
      have hcard_Xt : Nat.card Xtilde = Nat.card (alternatingGroup (Fin c)) :=
        (Nat.card_congr (Equiv.ofBijective (ψ.comp φ_X.symm.toMonoidHom) (hψ_bij.comp φ_X.symm.bijective))).symm
      have hcard_alt : Nat.card (alternatingGroup (Fin c)) ≤ Nat.factorial c := by
        calc Nat.card (alternatingGroup (Fin c)) ≤ Nat.card (Perm (Fin c)) := Subgroup.card_le_card_group _
          _ = Fintype.card (Perm (Fin c)) := Nat.card_eq_fintype_card
          _ = Nat.factorial c := by rw [Fintype.card_perm, Fintype.card_fin]
      have hfin_xt : Finite Xtilde := Nat.finite_of_card_ne_zero (by rw [hcard_Xt]; exact Nat.card_pos.ne')
      have : Fintype (MulAut Xtilde) := Fintype.ofFinite _
      have : Fintype (Xtilde × Xtilde) := Fintype.ofFinite _
      have hle_aut : Nat.card (MulAut Xtilde) ≤ Nat.card (Xtilde × Xtilde) := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; exact Fintype.card_le_of_injective _ hχ_inj_aut
      calc Nat.card χ.range ≤ Nat.card (MulAut Xtilde) := Subgroup.card_le_card_group χ.range
        _ ≤ Nat.card (Xtilde × Xtilde) := hle_aut
        _ = Nat.card Xtilde * Nat.card Xtilde := Nat.card_prod _ _
        _ ≤ Nat.factorial c * Nat.factorial c := by rw [hcard_Xt]; exact Nat.mul_le_mul hcard_alt hcard_alt
        _ = Nat.factorial c ^ 2 := (sq _).symm
    have hcard_ker : Nat.card χ.ker ≤ p ^ (b ^ 2) := by
      have : Module.Finite (ZMod p) B := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank (ZMod p) B)
      let eB := LinearEquiv.ofFinrankEq B (Fin b → ZMod p) (by rw [hfinB, Module.finrank_fin_fun])
      let eAB : TensorProduct (ZMod p) A B ≃ₗ[ZMod p] (Fin b → DeletedPermModule (ZMod p) c) :=
        (TensorProduct.congr eA eB).trans (TensorProduct.piScalarRight (ZMod p) (ZMod p) (DeletedPermModule (ZMod p) c) (Fin b))
      have heAB_act : ∀ (σ : Perm (Fin c)) (hσ : σ ∈ alternatingGroup (Fin c)) (w : TensorProduct (ZMod p) A B) (i : Fin b),
          eAB ((ψ (φ_X.symm ⟨σ, hσ⟩) : Perm _) w) i = deletedPermLinear (ZMod p) c σ (eAB w i) := by
        intro σ hσ w i
        obtain ⟨Lσ, hLσ⟩ := mem_gammaL_zmod_linearEquiv (hGL (hXt_le (ψ (φ_X.symm ⟨σ, hσ⟩)).2))
        induction w using TensorProduct.inductionOn with
        | tmul u v =>
          rw [hψ_act (φ_X.symm ⟨σ, hσ⟩) u v]
          simp only [eAB, LinearEquiv.trans_apply, TensorProduct.congr_tmul, TensorProduct.piScalarRight_apply,
            TensorProduct.piScalarRightHom_tmul, heA, MulEquiv.apply_symm_apply, map_smul]
        | add x y ihx ihy =>
          calc eAB ((ψ (φ_X.symm ⟨σ, hσ⟩) : Perm _) (x + y)) i = eAB (Lσ (x + y)) i := by rw [hLσ]
            _ = eAB (Lσ x) i + eAB (Lσ y) i := by rw [map_add, map_add, Pi.add_apply]
            _ = deletedPermLinear (ZMod p) c σ (eAB x i) + deletedPermLinear (ZMod p) c σ (eAB y i) := by rw [← hLσ, ← hLσ, ihx, ihy]
            _ = deletedPermLinear (ZMod p) c σ (eAB (x + y) i) := by rw [← map_add, ← Pi.add_apply, ← map_add]
      let toT : χ.ker → Fin b → Fin b → (DeletedPermModule (ZMod p) c →ₗ[ZMod p] DeletedPermModule (ZMod p) c) := fun g i j =>
        let L := (mem_gammaL_zmod_linearEquiv (hGL g.1.2)).choose
        let L' := eAB.toLinearMap.comp (L.toLinearMap.comp eAB.symm.toLinearMap)
        (LinearMap.proj i).comp (L'.comp (LinearMap.single (ZMod p) (fun _ => DeletedPermModule (ZMod p) c) j))
      have hTcomm : ∀ (g : χ.ker) (i j : Fin b) (σ : Perm (Fin c)) (_ : σ ∈ alternatingGroup (Fin c)) (v : DeletedPermModule (ZMod p) c),
          toT g i j (deletedPermLinear (ZMod p) c σ v) = deletedPermLinear (ZMod p) c σ (toT g i j v) := by
        intro g i j σ hσ v
        have hg1 := congrArg (fun z : Xtilde => z.1) (MulEquiv.ext_iff.1 g.2 (ψ (φ_X.symm ⟨σ, hσ⟩)))
        have hg1' : g.1.1 * (ψ (φ_X.symm ⟨σ, hσ⟩) : Perm _) * g.1.1⁻¹ = (ψ (φ_X.symm ⟨σ, hσ⟩) : Perm _) := hg1
        have hg_comm : g.1.1 * (ψ (φ_X.symm ⟨σ, hσ⟩) : Perm _) = (ψ (φ_X.symm ⟨σ, hσ⟩) : Perm _) * g.1.1 :=
          mul_inv_eq_iff_eq_mul.1 hg1'
        have hL := (mem_gammaL_zmod_linearEquiv (hGL g.1.2)).choose_spec
        have hinj_act : eAB.symm (LinearMap.single (ZMod p) (fun _ => DeletedPermModule (ZMod p) c) j (deletedPermLinear (ZMod p) c σ v)) =
            (ψ (φ_X.symm ⟨σ, hσ⟩) : Perm _) (eAB.symm (LinearMap.single (ZMod p) (fun _ => DeletedPermModule (ZMod p) c) j v)) := by
          apply eAB.injective; ext k; rw [eAB.apply_symm_apply, heAB_act σ hσ, eAB.apply_symm_apply]
          simp only [LinearMap.single_apply, Pi.single_apply]
          split_ifs with hkj <;> simp
        let L := (mem_gammaL_zmod_linearEquiv (hGL g.1.2)).choose
        change (eAB (L (eAB.symm (LinearMap.single (ZMod p) (fun _ => DeletedPermModule (ZMod p) c) j (deletedPermLinear (ZMod p) c σ v))))) i =
          deletedPermLinear (ZMod p) c σ ((eAB (L (eAB.symm (LinearMap.single (ZMod p) (fun _ => DeletedPermModule (ZMod p) c) j v)))) i)
        calc eAB (L (eAB.symm (LinearMap.single (ZMod p) (fun _ => DeletedPermModule (ZMod p) c) j (deletedPermLinear (ZMod p) c σ v)))) i
            = eAB (L ((ψ (φ_X.symm ⟨σ, hσ⟩) : Perm _) (eAB.symm (LinearMap.single (ZMod p) (fun _ => DeletedPermModule (ZMod p) c) j v)))) i := by rw [hinj_act]
          _ = eAB (g.1.1 ((ψ (φ_X.symm ⟨σ, hσ⟩) : Perm _) (eAB.symm (LinearMap.single (ZMod p) (fun _ => DeletedPermModule (ZMod p) c) j v)))) i := by rw [hL]
          _ = eAB ((ψ (φ_X.symm ⟨σ, hσ⟩) : Perm _) (g.1.1 (eAB.symm (LinearMap.single (ZMod p) (fun _ => DeletedPermModule (ZMod p) c) j v)))) i := by
              rw [← Perm.mul_apply, hg_comm, Perm.mul_apply]
          _ = deletedPermLinear (ZMod p) c σ (eAB (g.1.1 (eAB.symm (LinearMap.single (ZMod p) (fun _ => DeletedPermModule (ZMod p) c) j v))) i) :=
              heAB_act σ hσ _ i
          _ = deletedPermLinear (ZMod p) c σ (eAB (L (eAB.symm (LinearMap.single (ZMod p) (fun _ => DeletedPermModule (ZMod p) c) j v))) i) := by rw [← hL]
      let toL : χ.ker → Fin b → Fin b → ZMod p := fun g i j =>
        (deletedPerm_end_eq_smul hc5 (toT g i j) fun σ hσ v => hTcomm g i j σ hσ v).choose
      have htoL_spec : ∀ (g : χ.ker) (i j : Fin b) (v : DeletedPermModule (ZMod p) c), toT g i j v = toL g i j • v :=
        fun g i j v => (deletedPerm_end_eq_smul hc5 (toT g i j) fun σ hσ w => hTcomm g i j σ hσ w).choose_spec v
      have htoL_inj : Function.Injective toL := by
        intro g₁ g₂ h12; ext x
        rw [(mem_gammaL_zmod_linearEquiv (hGL g₁.1.2)).choose_spec, (mem_gammaL_zmod_linearEquiv (hGL g₂.1.2)).choose_spec]
        apply eAB.injective; set y := eAB x
        have hsum_y : y = ∑ j : Fin b, LinearMap.single (ZMod p) (fun _ => DeletedPermModule (ZMod p) c) j (y j) := by ext k; simp [Finset.sum_apply]
        have hx_eq : x = eAB.symm y := (eAB.symm_apply_apply x).symm
        conv_lhs => rw [hx_eq, hsum_y]
        conv_rhs => rw [hx_eq, hsum_y]
        simp only [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_; ext i
        change toT g₁ i j (y j) = toT g₂ i j (y j); rw [htoL_spec g₁ i j (y j), htoL_spec g₂ i j (y j), h12]
      have : Finite G' := Nat.finite_of_card_ne_zero (by rw [hG'_card]; exact Nat.card_pos.ne')
      have : Finite χ.ker := inferInstance
      have : Fintype χ.ker := Fintype.ofFinite _
      calc Nat.card χ.ker ≤ Fintype.card (Fin b → Fin b → ZMod p) := by
            rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_of_injective toL htoL_inj
        _ = p ^ (b ^ 2) := by simp [Fintype.card_pi, ZMod.card, sq, ← pow_mul]
    calc Nat.card G' = Nat.card χ.ker * Nat.card χ.range := by
          have := Subgroup.card_eq_card_quotient_mul_card_subgroup χ.ker; rw [mul_comm] at this; rw [this]
          congr 1; exact Nat.card_congr (QuotientGroup.quotientKerEquivRange χ).toEquiv
      _ ≤ p ^ (b ^ 2) * Nat.factorial c ^ 2 := Nat.mul_le_mul hcard_ker hcard_range
      _ = Nat.factorial c ^ 2 * p ^ (b ^ 2) := Nat.mul_comm _ _
  exact hcard_G.trans (Nat.mul_le_mul_left _ hcard_G0)

/-- Arithmetic lower bounds for `IsF3AltGalB1`: `10 ≤ c` and `p + 3 < c`. -/
lemma alt_b1_bounds_of_order {p a c n : ℕ} [Fact p.Prime] (ha : 3 ≤ a) (hc5 : 5 ≤ c)
    (hdim : (¬ p ∣ c ∧ a = c - 1) ∨ (p ∣ c ∧ a = c - 2)) (hn : n = p ^ a)
    (hcard : n ^ 8 < p ^ a * (Nat.factorial c ^ 2 * p ^ (1 ^ 2))) : 10 ≤ c ∧ p + 3 < c := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hc_le : c ≤ a + 2 := by rcases hdim with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have h1 : p ^ (7 * a) < Nat.factorial c ^ 2 * p := by
    have hpow : n ^ 8 = p ^ a * p ^ (7 * a) := by rw [hn, ← pow_mul, ← pow_add]; congr 1; ring
    rw [hpow] at hcard; simp only [pow_one, one_pow] at hcard; exact lt_of_mul_lt_mul_left hcard (Nat.zero_le _)
  have hc10 : 10 ≤ c := by
    by_contra hc9; rcases le_or_gt c 6 with hc6 | hc7_9
    · have hfac6 : Nat.factorial c ^ 2 ≤ 518400 := by
        have := Nat.factorial_le hc6; rw [show Nat.factorial 6 = 720 by decide] at this; nlinarith
      have h7a : p * 2 ^ 20 ≤ p ^ (7 * a) := (Nat.mul_le_mul_left p (Nat.pow_le_pow_left hp2 20)).trans
        ((pow_succ' p 20).symm ▸ Nat.pow_le_pow_right (by omega) (by omega))
      have h20 : 2 ^ 20 = 1048576 := by decide
      nlinarith
    · rcases eq_or_ne c 7 with rfl | hne7
      · have hfac7 : Nat.factorial 7 ^ 2 = 25401600 := by decide
        have h7a : p * 2 ^ 34 ≤ p ^ (7 * a) := (Nat.mul_le_mul_left p (Nat.pow_le_pow_left hp2 34)).trans
          ((pow_succ' p 34).symm ▸ Nat.pow_le_pow_right (by omega) (by omega : 35 ≤ 7 * a))
        have h34 : 2 ^ 34 = 17179869184 := by decide
        nlinarith
      · have hc9' : c ≤ 9 := by omega
        have hfac9 : Nat.factorial c ^ 2 ≤ 131681894400 := by
          have := Nat.factorial_le hc9'; rw [show Nat.factorial 9 = 362880 by decide] at this; nlinarith
        have h7a : p * 2 ^ 41 ≤ p ^ (7 * a) := (Nat.mul_le_mul_left p (Nat.pow_le_pow_left hp2 41)).trans
          ((pow_succ' p 41).symm ▸ Nat.pow_le_pow_right (by omega) (by omega : 42 ≤ 7 * a))
        have h41 : 2 ^ 41 = 2199023255552 := by decide
        nlinarith
  have hpc : p + 3 < c := by
    by_cases hp2' : p = 2; · omega
    · have hp3 : 3 ≤ p := by omega
      by_contra hcp; have hcp' : c ≤ p ^ 2 := by nlinarith
      have hfac : Nat.factorial c ^ 2 ≤ (p ^ 2) ^ (2 * c) :=
        (Nat.pow_le_pow_left (Nat.factorial_le_pow c) 2).trans (by rw [← pow_mul, mul_comm]; exact Nat.pow_le_pow_left hcp' _)
      have hlt : p ^ (7 * a) < p ^ (4 * c + 1) := lt_of_lt_of_le h1 ((Nat.mul_le_mul_right p hfac).trans
        (le_of_eq (by rw [← pow_mul, pow_succ]; ring_nf)))
      have := (Nat.pow_lt_pow_iff_right (by omega : 1 < p)).1 hlt; omega
  exact ⟨hc10, hpc⟩

/-- Arithmetic bounds for `IsF3AltGalBGe2`: `p ^ (2 * b) < c`, `17 ≤ c`, `2 * b < a`, `p ^ (b^2) < n`. -/
lemma alt_bGe2_bounds_of_order {p a b c n : ℕ} [Fact p.Prime] (ha : 3 ≤ a) (hb : 2 ≤ b) (hba : b ≤ a)
    (hc5 : 5 ≤ c) (hdim : (¬ p ∣ c ∧ a = c - 1) ∨ (p ∣ c ∧ a = c - 2)) (hn : n = p ^ (a * b))
    (hcard : n ^ 8 < p ^ (a * b) * (Nat.factorial c ^ 2 * p ^ (b ^ 2))) :
    p ^ (2 * b) < c ∧ 17 ≤ c ∧ 2 * b < a ∧ p ^ (b ^ 2) < n := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hc_le : c ≤ a + 2 := by rcases hdim with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have hb2_le : b ^ 2 ≤ a * b := by nlinarith
  have h1 : p ^ (6 * a * b) < Nat.factorial c ^ 2 := by
    have hpow : n ^ 8 = p ^ (a * b) * (p ^ (6 * a * b) * p ^ (a * b)) := by rw [hn, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
    have hlt := lt_of_lt_of_le hcard (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hb2_le)))
    rw [hpow] at hlt; exact lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_left hlt (Nat.zero_le _)) (Nat.zero_le _)
  have ha4 : 4 ≤ a := by
    by_contra ha3; have ha_eq : a = 3 := by omega
    have hfac5 : Nat.factorial c ^ 2 ≤ 14400 := by
      have := Nat.factorial_le (by omega : c ≤ 5); rw [show Nat.factorial 5 = 120 by decide] at this; nlinarith
    have h6 : 2 ^ 36 ≤ p ^ (6 * a * b) := (Nat.pow_le_pow_right (by norm_num) (by nlinarith)).trans (Nat.pow_le_pow_left hp2 _)
    have h236 : 14400 < 2 ^ 36 := by decide
    omega
  have hp2b : p ^ (2 * b) < c := by
    by_contra hcp; have hcp' : c ≤ p ^ (2 * b) := by omega
    have hfac : Nat.factorial c ^ 2 ≤ p ^ (2 * b * (2 * c)) :=
      (Nat.pow_le_pow_left (Nat.factorial_le_pow c) 2).trans
        (by rw [← pow_mul, mul_comm]; exact (Nat.pow_le_pow_left hcp' _).trans (by rw [← pow_mul]))
    have hexp := (Nat.pow_lt_pow_iff_right (by omega : 1 < p)).1 (lt_of_lt_of_le h1 hfac)
    have : 6 * a < 4 * c := by nlinarith
    omega
  have hp2b_16 : 16 ≤ p ^ (2 * b) := (by decide : 16 = 2 ^ 4).symm.trans_le
    ((Nat.pow_le_pow_right (by norm_num) (by omega : 4 ≤ 2 * b)).trans (Nat.pow_le_pow_left hp2 _))
  have hc17 : 17 ≤ c := by omega
  have h2ba : 2 * b < a := by
    have h2b_lt : ∀ b' : ℕ, 2 ≤ b' → 2 * b' + 2 < 2 ^ (2 * b') := fun b' hb' => by
      induction b' with | zero => omega | succ k ih =>
        rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
        · decide
        · have := ih hk2; have hpow2 : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by rw [mul_add, mul_one, pow_add]; norm_num; ring
          omega
    have : 2 * b + 2 < p ^ (2 * b) := lt_of_lt_of_le (h2b_lt b hb) (Nat.pow_le_pow_left hp2 _); omega
  exact ⟨hp2b, hc17, h2ba, by rw [hn]; exact Nat.pow_lt_pow_right (by omega : 1 < p) (by nlinarith : b ^ 2 < a * b)⟩
end F3AltStructure
end GaloisGroups.E2E.Primitive.PhaseC_HA
