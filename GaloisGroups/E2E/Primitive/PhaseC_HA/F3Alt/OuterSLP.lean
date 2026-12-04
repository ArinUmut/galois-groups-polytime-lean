import Mathlib
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.GraphGeometry
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.CameronGalois.SLPCost
import GaloisGroups.E2E.Three.AlgCore

set_option autoImplicit false

/-!
# `F3.alt` Outer Quotient SLPs & Distinctness Search (`GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.OuterSLP`)

Computable SLP builders, distinctness tester (`checkSLPsDistinctP`), and generator-lifting helpers
used by `OuterCert.lean` to recover `G₀ / (A_c × 1) ≤ C_2 × GL_b(p)` uniformly for all `p ≥ 2` and
all `b ≥ 1`:
1. `checkSLPsDistinctP` (`slpSepK`, `_sound`, `_complete`, `_cost`);
2. `starVecs` / `etaSExpr` / `deltaASExpr` (`Δ_A(d₀)` fixed by `A_c × GL_b(p)`, negated by odd `σ`);
3. `asymOrbitA` / `sigSExpr` (uniformly separates all `w₁ ≠ w₂ ∈ (Fin b → ZMod p) \ {0}` for
   `p = 2`, `p = 3`, and `p ≥ 5` while remaining `S_c`-invariant);
4. `outerPairs` / `outerSLPE` / `findD0P` / `findD1P` / `findLambdaP`;
5. `modelTransGens` / `modelAcGens` / `liftOuterPerm`.
-/

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial Equiv Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

/-! ### Section 1: Computable SLP distinctness test, `Δ_A`, `asymOrbitA`, and `outerSLPE` -/

/-- Precision parameter `K` for separating a list `E` of SLPs whose `Gal(f)`-conjugate closure has
at most `M_conj` elements. -/
def slpSepK (f : ℤ[X]) (E : List (SLP f.natDegree)) (M_conj : ℕ) : ℕ :=
  let Δ := (E.map slpΔ).sum + 1
  (Δ * (polySize f + 2) + 1) * M_conj ^ 2 + 2

/-- Test pairwise distinctness of `{slpVal ℓ Q : Q ∈ E}` at precision `2^{-(K+2)}`.

Uncharged local steps: those of `approxSLPRootsP` and `pairCheckFastP`. -/
def checkSLPsDistinctP (f : ℤ[X]) (a : List (ℚ × ℚ)) (K : ℕ)
    (E : List (SLP f.natDegree)) : GProg Bool := do
  let vals ← approxSLPRootsP f a (K + 2) E
  pairCheckFastP K vals

/-- Identity `b × b` matrix over `ZMod p`. -/
def idMatZMod (p b : ℕ) : Fin b → Fin b → ZMod p := fun i j => if i = j then 1 else 0

/-- All nonzero vectors in `Fin b → ZMod p` (`p^b - 1` entries, `Nodup`). -/
def nzBVecs (p b : ℕ) (hp : 2 ≤ p) : List (Fin b → ZMod p) :=
  ((List.finRange (p ^ b)).filter fun idx => idx.1 != 0).map (finToZvec p b hp)

/-- All invertible `b × b` matrix pairs `(T, T⁻¹)` over `ZMod p`, with `(I, I)` at index `0`. -/
def allGLBIdFirst (p b : ℕ) (hp : 2 ≤ p) :
    List ((Fin b → Fin b → ZMod p) × (Fin b → Fin b → ZMod p)) :=
  (idMatZMod p b, idMatZMod p b) ::
    (allGLB p b hp).filter fun pr => !isIdMatZMod p b pr.1

/-- Canonical enumeration of `Bool × GL_b(p)` with `(false, (I, I))` at index `0`. -/
def outerPairs (p b : ℕ) (hp : 2 ≤ p) :
    List (Bool × ((Fin b → Fin b → ZMod p) × (Fin b → Fin b → ZMod p))) :=
  (allGLBIdFirst p b hp).map (fun pr => (false, pr)) ++
  (allGLBIdFirst p b hp).map (fun pr => (true, pr))

/-- Star vectors `S_i := { r_{i j} ⊗ w : j ≠ i, w ≠ 0 }` (`(c - 1)(p^b - 1)` elements). -/
def starVecs (p c b : ℕ) (hp : 2 ≤ p) (i : Fin c) : List (Fin (altDim p c * b) → ZMod p) :=
  ((List.finRange c).filter fun j => j != i).flatMap fun j =>
    (nzBVecs p b hp).map fun w => tensorVec p (altDim p c) b (rootVecA p c i j) w

/-- `η_i(d₀) := ∏_{v ∈ S_i} (d₀ - α_{φ⁻¹(e v)})` as an `SExpr`. -/
def etaSExpr {n : ℕ} (p c b : ℕ) (hp : 2 ≤ p)
    (φ_inv : Fin (p ^ (altDim p c * b)) → Fin n) (d₀ : ℤ) (i : Fin c) : SExpr n :=
  let e := zvecEquivFin p (altDim p c * b) hp
  SExpr.prodE ((starVecs p c b hp i).map fun v => SExpr.sub (.const d₀) (.var (φ_inv (e v))))

/-- `Δ_A(d₀) := ∏_{i < j} (η_j(d₀) - η_i(d₀))` as an `SExpr` (fixed by `A_c × GL_b(p)`, negated by odd `σ`). -/
def deltaASExpr {n : ℕ} (p c b : ℕ) (hp : 2 ≤ p)
    (φ_inv : Fin (p ^ (altDim p c * b)) → Fin n) (d₀ : ℤ) : SExpr n :=
  SExpr.prodE ((List.finRange c).flatMap fun i =>
    ((List.finRange c).filter fun j => decide (i < j)).map fun j =>
      SExpr.sub (etaSExpr p c b hp φ_inv d₀ j) (etaSExpr p c b hp φ_inv d₀ i))

/-- `S_c`-invariant asymmetric orbit in `A = Fin (altDim p c) → ZMod p`:
* `p = 2`: `{ r_{i j} : i < j }`;
* `p = 3`: `{ r_{i j} + r_{i k} : i < j < k }` (`= -(e_i + e_j + e_k)`);
* `p ≥ 5`: `{ r_{i j} + r_{i k} : j < k, i ≠ j, i ≠ k }` (`= 2 e_i - e_j - e_k`). -/
def asymOrbitA (p c : ℕ) : List (Fin (altDim p c) → ZMod p) :=
  if p = 2 then
    (List.finRange c).flatMap fun i =>
      ((List.finRange c).filter fun j => decide (i < j)).map fun j => rootVecA p c i j
  else if p = 3 then
    (List.finRange c).flatMap fun i =>
      ((List.finRange c).filter fun j => decide (i < j)).flatMap fun j =>
        ((List.finRange c).filter fun k => decide (j < k)).map fun k =>
          rootVecA p c i j + rootVecA p c i k
  else
    (List.finRange c).flatMap fun i =>
      ((List.finRange c).filter fun j => j != i).flatMap fun j =>
        ((List.finRange c).filter fun k => k != i && decide (j < k)).map fun k =>
          rootVecA p c i j + rootVecA p c i k

/-- `sig(d₁, w) := ∏_{u ∈ asymOrbitA p c} (d₁ - α_{φ⁻¹(e (u ⊗ w))})` as an `SExpr`. -/
def sigSExpr {n : ℕ} (p c b : ℕ) (hp : 2 ≤ p)
    (φ_inv : Fin (p ^ (altDim p c * b)) → Fin n) (d₁ : ℤ) (w : Fin b → ZMod p) : SExpr n :=
  let e := zvecEquivFin p (altDim p c * b) hp
  SExpr.prodE ((asymOrbitA p c).map fun u =>
    SExpr.sub (.const d₁) (.var (φ_inv (e (tensorVec p (altDim p c) b u w)))))

/-- Outer resolvent expression `Q_{(ε, T)}(d₀, d₁, λ) := (-1)^ε Δ_A(d₀) + ∑_{k < b} λ^{k+1} sig(d₁, T e_k)`. -/
def outerSLPE {n : ℕ} (p c b : ℕ) (hp : 2 ≤ p)
    (φ_inv : Fin (p ^ (altDim p c * b)) → Fin n) (d₀ d₁ lam : ℤ)
    (ε : Bool) (T : Fin b → Fin b → ZMod p) : SExpr n :=
  let sgn : SExpr n := if ε then .const (-1) else .const 1
  let termA : SExpr n := .mul sgn (deltaASExpr p c b hp φ_inv d₀)
  let termsB : List (SExpr n) := (List.finRange b).map fun k =>
    .mul (.const (lam ^ (k.1 + 1))) (sigSExpr p c b hp φ_inv d₁ (fun j => T j k))
  .add termA (SExpr.sumE termsB)

/-- Search `d₀ ∈ {0, …, c^4}` so `{η_i(d₀) : i ∈ Fin c}` are pairwise distinct. -/
def findD0P (f : ℤ[X]) (a : List (ℚ × ℚ)) (p c b : ℕ) (hp : 2 ≤ p)
    (φ_inv : Fin (p ^ (altDim p c * b)) → Fin f.natDegree) : GProg (Option ℤ) :=
  let cands := (List.range (c ^ 4 + 1)).map fun k => (k : ℤ)
  firstSomeM (fun d₀ => do
    let E := (List.finRange c).map fun i => (etaSExpr p c b hp φ_inv d₀ i).toSLP
    let K := slpSepK f E (f.natDegree * c)
    let ok ← checkSLPsDistinctP f a K E
    pure (if ok then some d₀ else none)) cands

/-- Search `d₁ ∈ {0, …, c^5}` so `{sig(d₁, w) : w ∈ nzBVecs p b}` are pairwise distinct. -/
def findD1P (f : ℤ[X]) (a : List (ℚ × ℚ)) (p c b : ℕ) (hp : 2 ≤ p)
    (φ_inv : Fin (p ^ (altDim p c * b)) → Fin f.natDegree) : GProg (Option ℤ) :=
  let cands := (List.range (c ^ 5 + 1)).map fun k => (k : ℤ)
  firstSomeM (fun d₁ => do
    let E := (nzBVecs p b hp).map fun w => (sigSExpr p c b hp φ_inv d₁ w).toSLP
    let K := slpSepK f E (f.natDegree * p ^ b)
    let ok ← checkSLPsDistinctP f a K E
    pure (if ok then some d₁ else none)) cands

/-- Search `λ ∈ {1, …, M^2 * b + 1}` so `{Q_{(ε, T)}(d₀, d₁, λ)}` are pairwise distinct across `outerPairs`. -/
def findLambdaP (f : ℤ[X]) (a : List (ℚ × ℚ)) (p c b : ℕ) (hp : 2 ≤ p)
    (φ_inv : Fin (p ^ (altDim p c * b)) → Fin f.natDegree) (d₀ d₁ : ℤ) : GProg (Option ℤ) :=
  let ops := outerPairs p b hp
  let M := ops.length
  let cands := (List.range (M ^ 2 * b + 1)).map fun k => ((k + 1 : ℕ) : ℤ)
  firstSomeM (fun lam => do
    let E := ops.map fun pr => (outerSLPE p c b hp φ_inv d₀ d₁ lam pr.1 pr.2.1).toSLP
    let K := slpSepK f E (f.natDegree * M)
    let ok ← checkSLPsDistinctP f a K E
    pure (if ok then some lam else none)) cands

/-- Basis translation generators of `V` transported along `(φ, φ_inv)`. -/
def modelTransGens (p c b n : ℕ) (hp : 2 ≤ p)
    (φ : Fin n → Fin (p ^ (altDim p c * b))) (φ_inv : Fin (p ^ (altDim p c * b)) → Fin n) :
    List (Perm (Fin n)) :=
  (List.finRange (altDim p c * b)).map fun k =>
    conjPermVia φ φ_inv (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl (Pi.single k 1))

/-- Generators of `A_c × 1` transported along `(φ, φ_inv)` (via `dswapGens c`). -/
def modelAcGens (p c b n : ℕ) (hp : 2 ≤ p)
    (φ : Fin n → Fin (p ^ (altDim p c * b))) (φ_inv : Fin (p ^ (altDim p c * b)) → Fin n) :
    List (Perm (Fin n)) :=
  (dswapGens c).map fun σ =>
    conjPermVia φ φ_inv (modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ (idMatZMod p b) (idMatZMod p b))

/-- Lift an outer pair `(ε, (T, T⁻¹))` to a linear permutation in `Perm (Fin n)` with sign `ε`. -/
def liftOuterPerm (p c b n : ℕ) (hp : 2 ≤ p) (hc : 10 ≤ c)
    (φ : Fin n → Fin (p ^ (altDim p c * b))) (φ_inv : Fin (p ^ (altDim p c * b)) → Fin n)
    (pr : Bool × ((Fin b → Fin b → ZMod p) × (Fin b → Fin b → ZMod p))) : Perm (Fin n) :=
  let σ : Perm (Fin c) := if pr.1 then Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ else 1
  conjPermVia φ φ_inv (modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ pr.2.1 pr.2.2)

section OuterSLPComputable
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.slpSepK
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.checkSLPsDistinctP
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.idMatZMod
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.nzBVecs
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.allGLBIdFirst
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.outerPairs
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.starVecs
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.etaSExpr
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.deltaASExpr
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.asymOrbitA
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.sigSExpr
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.outerSLPE
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.findD0P
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.findD1P
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.findLambdaP
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.modelTransGens
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.modelAcGens
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.liftOuterPerm
end OuterSLPComputable

/-! ### Section 2: `checkSLPsDistinctP` soundness, completeness, and cost -/

noncomputable section OuterSLPProofs

lemma approxSLPRootsP_err {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (P : ℕ) (E : List (SLP f.natDegree)) :
    let vals := (approxSLPRootsP f a P E).run O
    vals.length = E.length ∧
    ∀ i : Fin E.length, ‖toC (vals.getD i.1 (0, 0)) - slpVal ℓ (E[i.1]'i.2)‖ < (2 : ℝ) ^ (-(P : ℤ)) := by
  set P_eval := slpRootsEvalPrec f E P
  have hc := labApprox_spec hO hg P_eval
  set c := (labApproxP f a P_eval).run O
  set y : Fin f.natDegree → ℚ × ℚ := fun i => c.getD i (0, 0)
  have hrun : (approxSLPRootsP f a P E).run O = E.map fun Q => Q.evalApprox P_eval y := by
    simp [approxSLPRootsP, Prog.run_bind, P_eval, c, y]
  refine ⟨by rw [hrun, List.length_map], fun i => ?_⟩
  have hget : ((approxSLPRootsP f a P E).run O).getD i.1 (0, 0) = (E[i.1]'i.2).evalApprox P_eval y := by
    rw [hrun, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact i.2), List.getElem_map]
  rw [hget]
  set Q := E[i.1]'i.2
  have hroot : ∀ k : Fin f.natDegree, ‖(ℓ k : ℂ)‖ ≤ 2 ^ polySize f := fun k => norm_root_le hg.1 (ℓ k).2
  have hxy : ∀ k : Fin f.natDegree, ‖toC (y k) - (ℓ k : ℂ)‖ ≤ ((2 : ℝ) ^ P_eval)⁻¹ := fun k => by
    have hk := (hc.2 k).le; rwa [zpow_neg, zpow_natCast] at hk
  have hΔQ : slpΔ Q ≤ (E.map slpΔ).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨Q, List.getElem_mem i.2, rfl⟩)
  have hp : slpΔ Q * (polySize f + 4) ≤ P_eval := by
    have := Nat.mul_le_mul_right (polySize f + 4) hΔQ
    dsimp only [P_eval, slpRootsEvalPrec]; omega
  have herr : ‖toC (Q.evalApprox P_eval y) - slpVal ℓ Q‖ ≤
      ((2 : ℝ) ^ P_eval)⁻¹ * 2 ^ (slpΔ Q * (polySize f + 4)) :=
    slp_err Q (fun k => (ℓ k : ℂ)) y hroot hxy hp
  have hlt : ((2 : ℝ) ^ P_eval)⁻¹ * 2 ^ (slpΔ Q * (polySize f + 4)) < (2 : ℝ) ^ (-(P : ℤ)) := by
    have hpow1 : (2 : ℝ) ^ (slpΔ Q * (polySize f + 4)) ≤
        2 ^ ((E.map slpΔ).sum * (polySize f + 4)) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hΔQ)
    have hpow2 : (2 : ℝ) ^ P_eval =
        2 ^ P * 2 ^ ((E.map slpΔ).sum * (polySize f + 4)) * 2 ^ 3 := by
      simp only [P_eval, slpRootsEvalPrec]
      rw [pow_add, pow_add]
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
  exact lt_of_le_of_lt herr hlt

/-- Soundness of `checkSLPsDistinctP` (unconditional on `K`!). -/
theorem checkSLPsDistinctP_sound {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (K : ℕ) (E : List (SLP f.natDegree))
    (hok : (checkSLPsDistinctP f a K E).run O = true) :
    Function.Injective fun i : Fin E.length => slpVal ℓ (E[i.1]'i.2) := by
  unfold checkSLPsDistinctP at hok
  rw [Prog.run_bind, run_pairCheckFastP hO] at hok
  obtain ⟨hlen, herr⟩ := approxSLPRootsP_err hO hg (K + 2) E
  set vals := (approxSLPRootsP f a (K + 2) E).run O
  intro i j hij
  by_contra hne
  have hdist_q : (1 / 4 : ℚ) ^ K < distSq (vals.getD i.1 (0, 0)) (vals.getD j.1 (0, 0)) :=
    hok i.1 j.1 (by omega) (by omega) (fun h => hne (Fin.ext h))
  have hdist_r : ((1 / 4 : ℝ) ^ K) < ‖toC (vals.getD i.1 (0, 0)) - toC (vals.getD j.1 (0, 0))‖ ^ 2 := by
    have hq : (((1 / 4 : ℚ) ^ K : ℚ) : ℝ) < (distSq (vals.getD i.1 (0, 0)) (vals.getD j.1 (0, 0)) : ℝ) := by
      exact_mod_cast hdist_q
    have hdsq : (distSq (vals.getD i.1 (0, 0)) (vals.getD j.1 (0, 0)) : ℝ) =
        ‖toC (vals.getD i.1 (0, 0)) - toC (vals.getD j.1 (0, 0))‖ ^ 2 := by
      simp only [distSq, toC, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im]
      push_cast; ring
    rw [← hdsq]
    simpa using hq
  have hnorm_gt : (2 : ℝ) ^ (-(K : ℤ)) < ‖toC (vals.getD i.1 (0, 0)) - toC (vals.getD j.1 (0, 0))‖ := by
    have hsq : ((2 : ℝ) ^ (-(K : ℤ))) ^ 2 = (1 / 4 : ℝ) ^ K := by
      rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm, pow_mul]
      norm_num; simp [one_div, inv_pow]
    nlinarith [norm_nonneg (toC (vals.getD i.1 (0, 0)) - toC (vals.getD j.1 (0, 0))),
      show (0 : ℝ) ≤ (2 : ℝ) ^ (-(K : ℤ)) by positivity]
  have htri : ‖toC (vals.getD i.1 (0, 0)) - toC (vals.getD j.1 (0, 0))‖ ≤
      ‖toC (vals.getD i.1 (0, 0)) - slpVal ℓ (E[i.1]'i.2)‖ +
      ‖toC (vals.getD j.1 (0, 0)) - slpVal ℓ (E[j.1]'j.2)‖ := by
    dsimp only at hij; rw [hij]
    have := norm_sub_le (toC (vals.getD i.1 (0, 0)) - slpVal ℓ (E[j.1]'j.2))
      (toC (vals.getD j.1 (0, 0)) - slpVal ℓ (E[j.1]'j.2))
    simpa [sub_sub_sub_cancel_right] using this
  have h2pow : (2 : ℝ) * (2 : ℝ) ^ (-((K + 2 : ℕ) : ℤ)) < (2 : ℝ) ^ (-(K : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_add, mul_inv]
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ K)⁻¹ := by positivity
    norm_num; linarith
  linarith [herr i, herr j]

/-- Completeness of `checkSLPsDistinctP` given a conjugate-closed algebraic-integer envelope `R_all`
of cardinality `≤ M_conj`. -/
theorem checkSLPsDistinctP_complete {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (E : List (SLP f.natDegree)) (M_conj : ℕ) (R_all : Finset ℂ)
    (hcc : ConjClosed R_all) (hint : ∀ x ∈ R_all, IsIntegral ℤ x)
    (hbnd : ∀ x ∈ R_all, ‖x‖ ≤ 2 ^ (((E.map slpΔ).sum + 1) * (polySize f + 2)))
    (hcard : R_all.card ≤ M_conj) (hmem : ∀ Q ∈ E, slpVal ℓ Q ∈ R_all)
    (hinj : Function.Injective fun i : Fin E.length => slpVal ℓ (E[i.1]'i.2)) :
    (checkSLPsDistinctP f a (slpSepK f E M_conj) E).run O = true := by
  set K := slpSepK f E M_conj
  unfold checkSLPsDistinctP
  rw [Prog.run_bind, run_pairCheckFastP hO]
  obtain ⟨hlen, herr⟩ := approxSLPRootsP_err hO hg (K + 2) E
  set vals := (approxSLPRootsP f a (K + 2) E).run O
  intro i j hi hj hij
  have hi' : i < E.length := by omega
  have hj' : j < E.length := by omega
  have hne : slpVal ℓ (E[i]'hi') ≠ slpVal ℓ (E[j]'hj') := fun h => hij (congrArg Fin.val (hinj (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj'⟩) h))
  set B : ℝ := 2 ^ (((E.map slpΔ).sum + 1) * (polySize f + 2))
  have hB1 : (1 : ℝ) ≤ B := one_le_pow₀ (by norm_num)
  have hsep := separation_of_card_le hcc hint hB1 hbnd hcard (hmem _ (List.getElem_mem hi'))
    (hmem _ (List.getElem_mem hj')) hne
  have h2B : (2 * B) ^ (M_conj ^ 2) = (2 : ℝ) ^ ((((E.map slpΔ).sum + 1) * (polySize f + 2) + 1) * M_conj ^ 2) := by
    have : 2 * B = (2 : ℝ) ^ (((E.map slpΔ).sum + 1) * (polySize f + 2) + 1) := by simp [B, pow_succ']
    rw [this, ← pow_mul]
  have hsep_K : (4 : ℝ) * (2 : ℝ) ^ (-(K : ℤ)) ≤ ‖slpVal ℓ (E[i]'hi') - slpVal ℓ (E[j]'hj')‖ := by
    have hpow : (4 : ℝ) * (2 : ℝ) ^ (-(K : ℤ)) = ((2 * B) ^ (M_conj ^ 2))⁻¹ := by
      rw [h2B, zpow_neg, zpow_natCast]
      have hKe : K = (((E.map slpΔ).sum + 1) * (polySize f + 2) + 1) * M_conj ^ 2 + 2 := rfl
      rw [hKe, pow_add, mul_inv]; norm_num; ring
    rw [hpow]; exact hsep
  have htri : ‖slpVal ℓ (E[i]'hi') - slpVal ℓ (E[j]'hj')‖ ≤
      ‖toC (vals.getD i (0, 0)) - slpVal ℓ (E[i]'hi')‖ +
      ‖toC (vals.getD i (0, 0)) - toC (vals.getD j (0, 0))‖ +
      ‖toC (vals.getD j (0, 0)) - slpVal ℓ (E[j]'hj')‖ := by
    have h1 := norm_sub_le (slpVal ℓ (E[i]'hi') - toC (vals.getD i (0, 0)))
      (slpVal ℓ (E[j]'hj') - toC (vals.getD i (0, 0)))
    have h2 := norm_sub_le (slpVal ℓ (E[j]'hj') - toC (vals.getD j (0, 0)))
      (toC (vals.getD i (0, 0)) - toC (vals.getD j (0, 0)))
    rw [sub_sub_sub_cancel_right] at h1 h2
    rw [norm_sub_rev (slpVal ℓ (E[i]'hi')) (toC (vals.getD i (0, 0)))] at h1
    rw [norm_sub_rev (slpVal ℓ (E[j]'hj')) (toC (vals.getD j (0, 0)))] at h2
    rw [norm_sub_rev (slpVal ℓ (E[j]'hj')) (toC (vals.getD i (0, 0)))] at h1
    rw [norm_sub_rev (toC (vals.getD i (0, 0))) (slpVal ℓ (E[j]'hj'))] at h1
    linarith
  have h2pow : (2 : ℝ) * (2 : ℝ) ^ (-((K + 2 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(K : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_add, mul_inv]
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ K)⁻¹ := by positivity
    norm_num; linarith
  have hnorm_gt : (2 : ℝ) ^ (-(K : ℤ)) < ‖toC (vals.getD i (0, 0)) - toC (vals.getD j (0, 0))‖ := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(K : ℤ)) := by positivity
    linarith [herr ⟨i, hi'⟩, herr ⟨j, hj'⟩]
  have hsq : ((1 / 4 : ℚ) ^ K : ℝ) < (distSq (vals.getD i (0, 0)) (vals.getD j (0, 0)) : ℝ) := by
    have hdsq : (distSq (vals.getD i (0, 0)) (vals.getD j (0, 0)) : ℝ) =
        ‖toC (vals.getD i (0, 0)) - toC (vals.getD j (0, 0))‖ ^ 2 := by
      simp only [distSq, toC, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im]
      push_cast; ring
    rw [hdsq]
    have heq : ((1 / 4 : ℚ) ^ K : ℝ) = ((2 : ℝ) ^ (-(K : ℤ))) ^ 2 := by
      rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm, pow_mul]; push_cast; norm_num; simp [one_div, inv_pow]
    rw [heq]; nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(K : ℤ)) by positivity]
  exact_mod_cast hsq

/-- Polynomial cost of `checkSLPsDistinctP`. -/
theorem checkSLPsDistinctP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ C : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (K : ℕ) (E : List (SLP f.natDegree)),
      (checkSLPsDistinctP f a K E).cost O ≤
        C * (f.natDegree + inSize f a + E.length + (E.map slpMeasure).sum + K + 2) ^ C := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨C₁, hC₁⟩ := approxSLPRootsP_cost hO hA
  let AV : ℕ → ℕ := fun X => C₁ * (X + 4) ^ C₁ + 6
  let G : ℕ → ℕ := fun X =>
    C₁ * (X + 4) ^ C₁ + X * X * (5 * (K₀ * (16 * AV X + 6) ^ K₀))
  have hAV : PolyB AV := polyB_add (polyB_mul (polyB_const C₁) (polyB_pow (polyB_add polyB_id (polyB_const 4)) C₁)) (polyB_const 6)
  have hG : PolyB G := polyB_add
    (polyB_mul (polyB_const C₁) (polyB_pow (polyB_add polyB_id (polyB_const 4)) C₁))
    (polyB_mul (polyB_mul polyB_id polyB_id) (polyB_mul (polyB_const 5)
      (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add (polyB_mul (polyB_const 16) hAV) (polyB_const 6)) K₀))))
  obtain ⟨C, hC⟩ := hG
  refine ⟨C, fun f a K E => le_trans ?_ (hC (f.natDegree + inSize f a + E.length + (E.map slpMeasure).sum + K))⟩
  set X := f.natDegree + inSize f a + E.length + (E.map slpMeasure).sum + K
  unfold checkSLPsDistinctP
  rw [Prog.cost_bind]
  obtain ⟨hsz, hcost1⟩ := hC₁ f a (K + 2) E
  have h1 : (approxSLPRootsP f a (K + 2) E).cost O ≤ C₁ * (X + 4) ^ C₁ :=
    hcost1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  set vals := (approxSLPRootsP f a (K + 2) E).run O
  have hvlen : vals.length = E.length := by simp [vals, approxSLPRootsP, Prog.run_bind]
  have hget_sz : ∀ k, approxSize (vals.getD k (0, 0)) ≤ AV X := fun k => by
    by_cases hk : k < vals.length
    · rw [List.getD_eq_getElem _ _ hk]
      have hmem : approxSize (vals[k]'hk) ≤ (vals.map approxSize).sum :=
        List.le_sum_of_mem (List.mem_map.2 ⟨vals[k]'hk, List.getElem_mem hk, rfl⟩)
      have hle : approxSize (vals[k]'hk) ≤ approxListSize vals := by unfold approxListSize; omega
      have hsz' : approxListSize vals ≤ C₁ * (X + 4) ^ C₁ :=
        hsz.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      exact hle.trans (hsz'.trans (by dsimp [AV]; omega))
    · rw [List.getD_eq_default _ _ (by omega)]; simp [AV, approxSize, ratSize, bitLen]
  have h2 : (pairCheckFastP K vals).cost O ≤ X * X * (5 * (K₀ * (16 * AV X + 6) ^ K₀)) :=
    (cost_pairCheckFastP hO hK₀ K vals hget_sz).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega)))
  dsimp only [G]; omega

/-! ### Section 3: Algebraic properties of `starVecs`, `deltaASExpr`, `asymOrbitA`, `outerPairs` -/

lemma nzBVecs_spec {p b : ℕ} [Fact p.Prime] (hp : 2 ≤ p) :
    (nzBVecs p b hp).Nodup ∧ ∀ w : Fin b → ZMod p, w ∈ nzBVecs p b hp ↔ w ≠ 0 := by
  have hnd : (nzBVecs p b hp).Nodup :=
    List.Nodup.map (zvecEquivFin p b hp).symm.injective ((List.nodup_finRange _).filter _)
  refine ⟨hnd, fun w => ?_⟩
  simp only [nzBVecs, List.mem_map, List.mem_filter, List.mem_finRange, true_and, bne_iff_ne]
  constructor
  · rintro ⟨idx, hne, rfl⟩ h0; apply hne
    have h0' : (zvecEquivFin p b hp).symm idx = 0 := h0
    have hidx : idx = zvecEquivFin p b hp 0 := by rw [← h0']; exact ((zvecEquivFin p b hp).apply_symm_apply idx).symm
    rw [hidx]; simp [zvecEquivFin, zvecToFin, digitsToNat_zero]
  · intro hw
    refine ⟨zvecEquivFin p b hp w, fun h0 => hw ?_, (zvecEquivFin p b hp).symm_apply_apply w⟩
    exact (zvecEquivFin p b hp).injective (Fin.ext (by rw [h0]; simp [zvecEquivFin, zvecToFin, digitsToNat_zero]))

/-- `starVecs` is `Nodup`, distinct across `i ≠ j`, and transforms as `starVecs i ↦ starVecs (σ i)`. -/
lemma starVecs_spec {p c b : ℕ} [Fact p.Prime] (hp : 2 ≤ p) (hc : 9 ≤ c) (hb : 1 ≤ b) :
    (∀ i : Fin c, (starVecs p c b hp i).Nodup) ∧
    (∀ i : Fin c, (starVecs p c b hp i).length ≤ c * p ^ b) ∧
    (∀ i j : Fin c, i ≠ j → ∃ v ∈ starVecs p c b hp i, v ∉ starVecs p c b hp j) ∧
    (∀ (σ : Perm (Fin c)) (T Tinv : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T Tinv) = true →
      isIdMatZMod p b (matMulZMod p b Tinv T) = true →
      ∀ (i : Fin c) (v : Fin (altDim p c * b) → ZMod p),
        v ∈ starVecs p c b hp (σ i) ↔ ∃ u ∈ starVecs p c b hp i, v = tensorActVec p c b σ T u) := by
  obtain ⟨hws_nd, hws_mem⟩ := nzBVecs_spec (p := p) (b := b) hp
  have hmem : ∀ (i : Fin c) (v : Fin (altDim p c * b) → ZMod p),
      v ∈ starVecs p c b hp i ↔ ∃ j : Fin c, j ≠ i ∧ ∃ w : Fin b → ZMod p, w ≠ 0 ∧
        v = tensorVec p (altDim p c) b (rootVecA p c i j) w := fun i v => by
    simp only [starVecs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, bne_iff_ne, hws_mem]
    exact ⟨fun ⟨j, hj, w, hw, h⟩ => ⟨j, hj, w, hw, h.symm⟩, fun ⟨j, hj, w, hw, h⟩ => ⟨j, hj, w, hw, h.symm⟩⟩
  refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_, fun σ T Tinv h1 h2 i v => ?_⟩
  · unfold starVecs
    refine List.nodup_flatMap.2 ⟨fun j hj => ?_, ?_⟩
    · have hji : i ≠ j := (bne_iff_ne.1 (List.mem_filter.1 hj).2).symm
      refine List.Nodup.map_on (fun w₁ hw1 w₂ hw2 heq => ?_) hws_nd
      rcases (tensorVec_rootVecA_eq_iff hc hb hji hji ((hws_mem w₁).1 hw1) ((hws_mem w₂).1 hw2)).1 heq with
        ⟨_, _, hw⟩ | ⟨habs, _, _⟩
      · exact hw
      · exact absurd habs hji
    · refine ((List.nodup_finRange c).filter _).imp_of_mem fun {j₁ j₂} hj1 hj2 hne v hm1 hm2 => ?_
      have h1 : i ≠ j₁ := (bne_iff_ne.1 (List.mem_filter.1 hj1).2).symm
      have h2 : i ≠ j₂ := (bne_iff_ne.1 (List.mem_filter.1 hj2).2).symm
      obtain ⟨w₁, hw1, he1⟩ := List.mem_map.1 hm1; obtain ⟨w₂, hw2, he2⟩ := List.mem_map.1 hm2
      rcases (tensorVec_rootVecA_eq_iff hc hb h1 h2 ((hws_mem w₁).1 hw1) ((hws_mem w₂).1 hw2)).1 (he1.trans he2.symm) with
        ⟨_, hj, _⟩ | ⟨habs, _, _⟩
      · exact hne hj
      · exact absurd habs h2
  · unfold starVecs
    rw [List.length_flatMap]
    have hws_len : (nzBVecs p b hp).length ≤ p ^ b := by
      unfold nzBVecs; rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp)
    calc (((List.finRange c).filter fun j => j != i).map fun j => ((nzBVecs p b hp).map _).length).sum
        = (((List.finRange c).filter fun j => j != i).map fun _ => (nzBVecs p b hp).length).sum := by
          congr 1; apply List.map_congr_left; intro _ _; exact List.length_map _
      _ = ((List.finRange c).filter fun j => j != i).length * (nzBVecs p b hp).length := by simp
      _ ≤ c * p ^ b := Nat.mul_le_mul ((List.length_filter_le _ _).trans (by simp)) hws_len
  · let k : Fin c := if i.1 = 0 then (if j.1 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩)
      else if j.1 = 0 then (if i.1 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩) else ⟨0, by omega⟩
    have hki : k ≠ i := by dsimp [k]; split_ifs <;> intro h <;> (have := congrArg Fin.val h; simp at this; omega)
    have hkj : k ≠ j := by dsimp [k]; split_ifs <;> intro h <;> (have := congrArg Fin.val h; simp at this; omega)
    let w0 : Fin b → ZMod p := Pi.single ⟨0, hb⟩ 1
    have hw0 : w0 ≠ 0 := fun h => by have := congrFun h ⟨0, hb⟩; simp [w0] at this
    refine ⟨tensorVec p (altDim p c) b (rootVecA p c i k) w0, (hmem i _).2 ⟨k, hki, w0, hw0, rfl⟩, fun hm => ?_⟩
    obtain ⟨l, hlj, w', hw', heq⟩ := (hmem j _).1 hm
    rcases (tensorVec_rootVecA_eq_iff hc hb hki.symm hlj.symm hw0 hw').1 heq with ⟨hA, _, _⟩ | ⟨_, hB, _⟩
    · exact hij hA
    · exact hkj hB
  · have hm1 : matMulZMod p b T Tinv = idMatZMod p b := funext fun a => funext fun d => by
      simpa [idMatZMod] using List.all_eq_true.1 (List.all_eq_true.1 h1 a (List.mem_finRange a)) d (List.mem_finRange d)
    have hm2 : matMulZMod p b Tinv T = idMatZMod p b := funext fun a => funext fun d => by
      simpa [idMatZMod] using List.all_eq_true.1 (List.all_eq_true.1 h2 a (List.mem_finRange a)) d (List.mem_finRange d)
    have hT_ne : ∀ w : Fin b → ZMod p, w ≠ 0 → (fun r => ∑ l : Fin b, T r l * w l) ≠ 0 := fun w hw h0 => by
      apply hw; funext l
      have hsum : ∑ r : Fin b, Tinv l r * (∑ s : Fin b, T r s * w s) = 0 :=
        Finset.sum_eq_zero fun r _ => by
          have hr : ∑ s : Fin b, T r s * w s = 0 := congrFun h0 r
          rw [hr, mul_zero]
      simp only [Finset.mul_sum] at hsum; rw [Finset.sum_comm] at hsum
      have hrew : ∀ s : Fin b, ∑ r : Fin b, Tinv l r * (T r s * w s) = matMulZMod p b Tinv T l s * w s := fun s => by
        simp only [matMulZMod, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
      simp only [hrew, hm2, idMatZMod] at hsum
      rw [Finset.sum_eq_single l] at hsum
      · simpa using hsum
      · intro s _ hsl; simp [Ne.symm hsl]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    rw [hmem (σ i) v]
    constructor
    · rintro ⟨j', hj', w', hw', rfl⟩
      let w : Fin b → ZMod p := fun r => ∑ l : Fin b, Tinv r l * w' l
      have hTw : (fun r => ∑ l : Fin b, T r l * w l) = w' := funext fun r => by
        simp only [w, Finset.mul_sum]; rw [Finset.sum_comm]
        have hrew : ∀ s : Fin b, ∑ l : Fin b, T r l * (Tinv l s * w' s) = matMulZMod p b T Tinv r s * w' s := fun s => by
          simp only [matMulZMod, Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => by ring
        simp only [hrew, hm1, idMatZMod]
        rw [Finset.sum_eq_single r]
        · simp
        · intro s _ hsr; simp [Ne.symm hsr]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      have hw : w ≠ 0 := fun h0 => hw' (by rw [← hTw]; funext r; simp [h0])
      refine ⟨tensorVec p (altDim p c) b (rootVecA p c i (σ⁻¹ j')) w,
        (hmem i _).2 ⟨σ⁻¹ j', fun h => hj' (by rw [← h]; simp), w, hw, rfl⟩, ?_⟩
      rw [tensorActVec_tensorVec (by omega) hb, permActA_rootVecA (by omega), hTw]
      simp
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨j, hji, w, hw, rfl⟩ := (hmem i u).1 hu
      rw [tensorActVec_tensorVec (by omega) hb, permActA_rootVecA (by omega)]
      exact ⟨σ j, σ.injective.ne hji, fun r => ∑ l : Fin b, T r l * w l, hT_ne w hw, rfl⟩

private lemma list_sum_map_le_mul {α : Type*} (l : List α) (g : α → ℕ) (M : ℕ)
    (hM : ∀ x ∈ l, g x ≤ M) : (l.map g).sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha := hM a List.mem_cons_self
    have ht := ih (fun x hx => hM x (List.mem_cons_of_mem a hx))
    omega

private lemma list_flatMap_length_le_mul {α β : Type*} (l : List α) (g : α → List β) (M : ℕ)
    (hM : ∀ x ∈ l, (g x).length ≤ M) : (l.flatMap g).length ≤ l.length * M := by
  rw [List.length_flatMap]
  exact list_sum_map_le_mul l (fun x => (g x).length) M hM

private lemma zmod3_two_eq_neg_one : (2 : ZMod 3) = -1 := by decide
private lemma zmod3_neg_one_ne_zero_mul : (-1 : ZMod 3) ≠ 0 * -1 := by decide
private lemma zmod3_neg_one_ne_two_mul : (-1 : ZMod 3) ≠ 2 * -1 := by decide

/-- `asymOrbitA` is `Nodup`, `S_c`-invariant, has length `≤ c^3`, consists of nonzero vectors,
and is NOT invariant under any scalar `λ ∈ (ZMod p)ˣ \ {1}` (`10 ≤ c`). -/
lemma asymOrbitA_spec {p c : ℕ} [Fact p.Prime] (hc : 10 ≤ c) :
    (asymOrbitA p c).Nodup ∧
    (asymOrbitA p c).length ≤ c ^ 3 ∧
    (∀ u ∈ asymOrbitA p c, u ≠ 0) ∧
    (∀ (σ : Perm (Fin c)) (u : Fin (altDim p c) → ZMod p),
      u ∈ asymOrbitA p c ↔ permActA p c σ u ∈ asymOrbitA p c) ∧
    (∀ (u₁ u₂ : Fin (altDim p c) → ZMod p) (r : ZMod p),
      u₁ ∈ asymOrbitA p c → u₂ ∈ asymOrbitA p c → u₁ = r • u₂ → r = 1 ∧ u₁ = u₂) := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  -- Helper: lifting `projAltVec p c v₁ = r • projAltVec p c v₂` for `sumZero` vectors of support `≤ 6 < c` forces `v₁ = r • v₂`!
  have hlift_eq : ∀ (v₁ v₂ : Fin c → ZMod p) (r : ZMod p),
      ∑ t : Fin c, v₁ t = 0 → ∑ t : Fin c, v₂ t = 0 →
      (∃ t₀ : Fin c, v₁ t₀ = 0 ∧ v₂ t₀ = 0) →
      projAltVec p c v₁ = r • projAltVec p c v₂ → v₁ = r • v₂ := by
    intro v₁ v₂ r hs1 hs2 ⟨t₀, h1, h2⟩ hproj
    have hdiff_proj : projAltVec p c (v₁ - r • v₂) = 0 := by
      have hlin : projAltVec p c (v₁ - r • v₂) = projAltVec p c v₁ - r • projAltVec p c v₂ := by
        funext k; unfold projAltVec; split_ifs <;> simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> ring
      rw [hlin, hproj, sub_self]
    have hsum_d : ∑ t : Fin c, (v₁ - r • v₂) t = 0 := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hs1, hs2, mul_zero, sub_self]
    have hconst : ∃ s : ZMod p, v₁ - r • v₂ = fun _ => s := by
      unfold projAltVec at hdiff_proj
      by_cases hdiv : p ∣ c
      · rw [dif_pos hdiv] at hdiff_proj
        refine ⟨(v₁ - r • v₂) ⟨0, by omega⟩, funext fun k => ?_⟩
        by_cases hk0 : k.1 = 0
        · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0]
        · by_cases hkc : k.1 < c - 1
          · have hk := congrFun hdiff_proj ⟨k.1 - 1, by simp [altDim, hdiv]; omega⟩
            simp only [Pi.zero_apply] at hk
            have heq_idx : (⟨k.1 - 1 + 1, by have := k.isLt; omega⟩ : Fin c) = k := Fin.ext (by dsimp; omega)
            rw [heq_idx] at hk; exact sub_eq_zero.1 hk
          · have hkeq : k = ⟨c - 1, by omega⟩ := Fin.ext (by dsimp; have := k.isLt; omega)
            rw [hkeq]
            have hsum_all : ∑ t : Fin c, (v₁ - r • v₂) t =
                (v₁ - r • v₂) ⟨c - 1, by omega⟩ + ((c - 1 : ℕ) : ZMod p) * (v₁ - r • v₂) ⟨0, by omega⟩ := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨c - 1, by omega⟩ : Fin c))]
              congr 1
              have hval : ∀ t ∈ Finset.univ.erase (⟨c - 1, by omega⟩ : Fin c),
                  (v₁ - r • v₂) t = (v₁ - r • v₂) ⟨0, by omega⟩ := fun t ht => by
                have hne : t ≠ ⟨c - 1, by omega⟩ := (Finset.mem_erase.1 ht).1
                have ht_lt : t.1 < c - 1 := by
                  have h1 := t.isLt
                  have h2 : t.1 ≠ c - 1 := fun h => hne (Fin.ext h)
                  omega
                by_cases ht0 : t.1 = 0
                · rw [show t = ⟨0, by omega⟩ from Fin.ext ht0]
                · have hk := congrFun hdiff_proj ⟨t.1 - 1, by simp [altDim, hdiv]; omega⟩
                  simp only [Pi.zero_apply] at hk
                  have heq_idx : (⟨t.1 - 1 + 1, by have := t.isLt; omega⟩ : Fin c) = t := Fin.ext (by dsimp; omega)
                  rw [heq_idx] at hk; exact sub_eq_zero.1 hk
              rw [Finset.sum_congr rfl hval, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hc0 : (c : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff c p).2 hdiv
            have hc1 : ((c - 1 : ℕ) : ZMod p) = -1 := by
              have : ((c - 1 : ℕ) : ZMod p) + 1 = (c : ZMod p) := by
                rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
              linear_combination this + hc0
            rw [hsum_all, hc1] at hsum_d; linear_combination hsum_d
      · rw [dif_neg hdiv] at hdiff_proj
        refine ⟨0, funext fun k => ?_⟩
        by_cases hkc : k.1 < c - 1
        · have hk := congrFun hdiff_proj ⟨k.1, by simp [altDim, hdiv]; omega⟩
          simpa using hk
        · have hkeq : k = ⟨c - 1, by omega⟩ := Fin.ext (by dsimp; have := k.isLt; omega)
          rw [hkeq]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨c - 1, by omega⟩ : Fin c))] at hsum_d
          have hzero : ∑ t ∈ Finset.univ.erase (⟨c - 1, by omega⟩ : Fin c), (v₁ - r • v₂) t = 0 :=
            Finset.sum_eq_zero fun t ht => by
              have hne : t ≠ ⟨c - 1, by omega⟩ := (Finset.mem_erase.1 ht).1
              have ht_lt : t.1 < c - 1 := by
                have h1 := t.isLt
                have h2 : t.1 ≠ c - 1 := fun h => hne (Fin.ext h)
                omega
              have hk := congrFun hdiff_proj ⟨t.1, by simp [altDim, hdiv]; omega⟩
              simpa using hk
          rw [hzero, add_zero] at hsum_d; exact hsum_d
    obtain ⟨s, hs⟩ := hconst
    have hs0 : s = 0 := by have := congrFun hs t₀; simp [h1, h2] at this; exact this.symm
    subst hs0; exact sub_eq_zero.1 hs
  -- Now split `p = 2`, `p = 3`, `p ≥ 5`!
  unfold asymOrbitA
  by_cases hp2' : p = 2
  · subst hp2'; rw [if_pos rfl]
    have hmem : ∀ u, u ∈ ((List.finRange c).flatMap fun i => ((List.finRange c).filter fun j => decide (i < j)).map fun j => rootVecA 2 c i j) ↔
        ∃ i j : Fin c, i < j ∧ u = rootVecA 2 c i j := fun u => by
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨fun ⟨i, j, hij, h⟩ => ⟨i, j, hij, h.symm⟩, fun ⟨i, j, hij, h⟩ => ⟨i, j, hij, h.symm⟩⟩
    have huniq : ∀ i₁ j₁ i₂ j₂ : Fin c, i₁ < j₁ → i₂ < j₂ → rootVecA 2 c i₁ j₁ = rootVecA 2 c i₂ j₂ →
        i₁ = i₂ ∧ j₁ = j₂ := fun i₁ j₁ i₂ j₂ h1 h2 heq => by
      have hten : tensorVec 2 (altDim 2 c) 1 (rootVecA 2 c i₁ j₁) (fun _ => 1) =
          tensorVec 2 (altDim 2 c) 1 (rootVecA 2 c i₂ j₂) (fun _ => 1) := by rw [heq]
      rcases (tensorVec_rootVecA_eq_iff (by omega) le_rfl (ne_of_lt h1) (ne_of_lt h2)
        (fun h => one_ne_zero (congrFun h 0)) (fun h => one_ne_zero (congrFun h 0))).1 hten with
        ⟨hA, hB, _⟩ | ⟨hA, hB, _⟩
      · exact ⟨hA, hB⟩
      · omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine List.nodup_flatMap.2 ⟨fun i _ => ?_, ?_⟩
      · exact List.Nodup.map_on (fun j₁ hj1 j₂ hj2 heq =>
          (huniq i j₁ i j₂ (by simpa using (List.mem_filter.1 hj1).2) (by simpa using (List.mem_filter.1 hj2).2) heq).2)
          ((List.nodup_finRange c).filter _)
      · refine (List.nodup_finRange c).imp_of_mem fun {i₁ i₂} _ _ hne u hm1 hm2 => ?_
        obtain ⟨j₁, hj1, he1⟩ := List.mem_map.1 hm1; obtain ⟨j₂, hj2, he2⟩ := List.mem_map.1 hm2
        exact hne (huniq i₁ j₁ i₂ j₂ (by simpa using (List.mem_filter.1 hj1).2)
          (by simpa using (List.mem_filter.1 hj2).2) (he1.trans he2.symm)).1
    · have hlen := list_flatMap_length_le_mul (List.finRange c)
        (fun i => ((List.finRange c).filter fun j => decide (i < j)).map fun j => rootVecA 2 c i j) c
        (fun i _ => by rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp))
      rw [List.length_finRange] at hlen; nlinarith
    · intro u hu; obtain ⟨i, j, hij, rfl⟩ := (hmem u).1 hu
      intro h0
      exact tensorVec_rootVecA_ne_zero (p := 2) (b := 1) (by omega) le_rfl (ne_of_lt hij)
        (fun h : (fun _ : Fin 1 => (1 : ZMod 2)) = 0 => one_ne_zero (congrFun h 0))
        (by funext k; simp [tensorVec, matToVec, h0])
    · intro σ u; rw [hmem u, hmem (permActA 2 c σ u)]
      have hsym : ∀ a b : Fin c, rootVecA 2 c b a = rootVecA 2 c a b := fun a b => by
        rw [rootVecA_neg]; funext k; exact CharTwo.neg_eq _
      constructor
      · rintro ⟨i, j, hij, rfl⟩; rw [permActA_rootVecA (by omega)]
        rcases lt_or_gt_of_ne (σ.injective.ne (ne_of_lt hij)) with h | h
        · exact ⟨σ i, σ j, h, rfl⟩
        · exact ⟨σ j, σ i, h, hsym _ _⟩
      · rintro ⟨i, j, hij, h⟩
        have hu : u = rootVecA 2 c (σ⁻¹ i) (σ⁻¹ j) := by
          rw [← permActA_one (by omega) u, ← inv_mul_cancel σ, permActA_mul (by omega), h, permActA_rootVecA (by omega)]
        rcases lt_or_gt_of_ne (σ⁻¹.injective.ne (ne_of_lt hij)) with h' | h'
        · exact ⟨σ⁻¹ i, σ⁻¹ j, h', hu⟩
        · exact ⟨σ⁻¹ j, σ⁻¹ i, h', hu.trans (hsym _ _)⟩
    · intro u₁ u₂ r hu₁ _ heq
      have hu1_ne : u₁ ≠ 0 := by
        obtain ⟨i, j, hij, rfl⟩ := (hmem u₁).1 hu₁
        intro h0
        exact tensorVec_rootVecA_ne_zero (p := 2) (b := 1) (by omega) le_rfl (ne_of_lt hij)
          (fun h : (fun _ : Fin 1 => (1 : ZMod 2)) = 0 => one_ne_zero (congrFun h 0))
          (by funext k; simp [tensorVec, matToVec, h0])
      fin_cases r
      · change u₁ = (0 : ZMod 2) • u₂ at heq; rw [zero_smul] at heq; exact absurd heq hu1_ne
      · change u₁ = (1 : ZMod 2) • u₂ at heq; rw [one_smul] at heq; exact ⟨rfl, heq⟩
  · rw [if_neg hp2']
    let vec3 (i j k : Fin c) : Fin c → ZMod p := fun t =>
      (if t = i then (2 : ZMod p) else 0) - (if t = j then 1 else 0) - (if t = k then 1 else 0)
    have hvec3_sum : ∀ i j k : Fin c, ∑ t : Fin c, vec3 i j k t = 0 := fun i j k => by
      simp only [vec3, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hvec3_proj : ∀ i j k : Fin c, rootVecA p c i j + rootVecA p c i k = projAltVec p c (vec3 i j k) := fun i j k => by
      funext t; simp only [Pi.add_apply, rootVecA, projAltVec]; split_ifs <;> simp only [vec3] <;> split_ifs <;> ring
    have hex_zero : ∀ i₁ j₁ k₁ i₂ j₂ k₂ : Fin c,
        ∃ t₀ : Fin c, vec3 i₁ j₁ k₁ t₀ = 0 ∧ vec3 i₂ j₂ k₂ t₀ = 0 := fun i₁ j₁ k₁ i₂ j₂ k₂ => by
      have hcard : ({i₁, j₁, k₁, i₂, j₂, k₂} : Finset (Fin c)).card ≤ 6 := by
        calc ({i₁, j₁, k₁, i₂, j₂, k₂} : Finset (Fin c)).card
            ≤ ({j₁, k₁, i₂, j₂, k₂} : Finset (Fin c)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({k₁, i₂, j₂, k₂} : Finset (Fin c)).card + 2 := by linarith [Finset.card_insert_le j₁ {k₁, i₂, j₂, k₂}]
          _ ≤ ({i₂, j₂, k₂} : Finset (Fin c)).card + 3 := by linarith [Finset.card_insert_le k₁ {i₂, j₂, k₂}]
          _ ≤ ({j₂, k₂} : Finset (Fin c)).card + 4 := by linarith [Finset.card_insert_le i₂ {j₂, k₂}]
          _ ≤ 6 := by linarith [Finset.card_le_two (a := j₂) (b := k₂)]
      have hne : ({i₁, j₁, k₁, i₂, j₂, k₂} : Finset (Fin c))ᶜ.Nonempty :=
        Finset.card_pos.1 (by rw [Finset.card_compl, Fintype.card_fin]; omega)
      obtain ⟨t₀, ht₀⟩ := hne
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at ht₀
      refine ⟨t₀, ?_, ?_⟩
      · simp [vec3, ht₀.1, ht₀.2.1, ht₀.2.2.1]
      · simp [vec3, ht₀.2.2.2.1, ht₀.2.2.2.2.1, ht₀.2.2.2.2.2]
    by_cases hp3' : p = 3
    · subst hp3'; rw [if_pos rfl]
      have hvec3_sym : ∀ {i j k : Fin c}, i ≠ j → i ≠ k → j ≠ k →
          vec3 i j k = fun t => if t = i ∨ t = j ∨ t = k then (-1 : ZMod 3) else 0 := fun {i j k} hij hik hjk => by
        funext t; dsimp only [vec3]
        by_cases h1 : t = i
        · subst h1; simp [hij, hik]; exact zmod3_two_eq_neg_one
        · by_cases h2 : t = j
          · subst h2; simp [h1, hjk]
          · by_cases h3 : t = k
            · subst h3; simp [h1, h2]
            · simp [h1, h2, h3]
      have hkey3 : ∀ {i₁ j₁ k₁ i₂ j₂ k₂ : Fin c} (_ : i₁ ≠ j₁) (_ : i₁ ≠ k₁) (_ : j₁ ≠ k₁)
          (_ : i₂ ≠ j₂) (_ : i₂ ≠ k₂) (_ : j₂ ≠ k₂) (r : ZMod 3),
          rootVecA 3 c i₁ j₁ + rootVecA 3 c i₁ k₁ = r • (rootVecA 3 c i₂ j₂ + rootVecA 3 c i₂ k₂) →
          r = 1 ∧ ({i₁, j₁, k₁} : Finset (Fin c)) = {i₂, j₂, k₂} := by
        intro i₁ j₁ k₁ i₂ j₂ k₂ h11 h12 h13 h21 h22 h23 r heq
        rw [hvec3_proj, hvec3_proj] at heq
        have hv := hlift_eq (vec3 i₁ j₁ k₁) (vec3 i₂ j₂ k₂) r (hvec3_sum _ _ _) (hvec3_sum _ _ _)
          (hex_zero _ _ _ _ _ _) heq
        rw [hvec3_sym h11 h12 h13, hvec3_sym h21 h22 h23] at hv
        have hr1 : r = 1 := by
          have hi1 := congrFun hv i₁
          simp only [true_or, ↓reduceIte, Pi.smul_apply, smul_eq_mul] at hi1
          split_ifs at hi1 with hm
          · fin_cases r
            · exact absurd hi1 zmod3_neg_one_ne_zero_mul
            · rfl
            · exact absurd hi1 zmod3_neg_one_ne_two_mul
          · simp at hi1
        subst hr1; refine ⟨rfl, ?_⟩
        ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
        have ht := congrFun hv t; simp only [one_smul] at ht
        by_cases hL : t = i₁ ∨ t = j₁ ∨ t = k₁ <;> by_cases hR : t = i₂ ∨ t = j₂ ∨ t = k₂
        · simp [hL, hR]
        · simp [hL, hR] at ht
        · simp [hL, hR] at ht
        · simp [hL, hR]
      have hmem : ∀ u, u ∈ ((List.finRange c).flatMap fun i => ((List.finRange c).filter fun j => decide (i < j)).flatMap fun j =>
          ((List.finRange c).filter fun k => decide (j < k)).map fun k => rootVecA 3 c i j + rootVecA 3 c i k) ↔
          ∃ i j k : Fin c, i < j ∧ j < k ∧ u = rootVecA 3 c i j + rootVecA 3 c i k := fun u => by
        simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact ⟨fun ⟨i, j, hij, k, hjk, h⟩ => ⟨i, j, k, hij, hjk, h.symm⟩,
               fun ⟨i, j, k, hij, hjk, h⟩ => ⟨i, j, hij, k, hjk, h.symm⟩⟩
      have htriple_eq : ∀ {i₁ j₁ k₁ i₂ j₂ k₂ : Fin c}, i₁ < j₁ → j₁ < k₁ → i₂ < j₂ → j₂ < k₂ →
          ({i₁, j₁, k₁} : Finset (Fin c)) = {i₂, j₂, k₂} → i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ := by
        intro i₁ j₁ k₁ i₂ j₂ k₂ h1a h1b h2a h2b hset
        have hm : ∀ x, x ∈ ({i₁, j₁, k₁} : Finset (Fin c)) ↔ x ∈ ({i₂, j₂, k₂} : Finset (Fin c)) := fun x => by rw [hset]
        have hi1 : i₁ = i₂ := by
          have h1 := (hm i₁).1 (by simp); have h2 := (hm i₂).2 (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2; omega
        subst hi1
        have hk1 : k₁ = k₂ := by
          have h1 := (hm k₁).1 (by simp); have h2 := (hm k₂).2 (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2; omega
        subst hk1
        have hj1 : j₁ = j₂ := by
          have h1 := (hm j₁).1 (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1; omega
        exact ⟨rfl, hj1, rfl⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · refine List.nodup_flatMap.2 ⟨fun i _ => List.nodup_flatMap.2 ⟨fun j hj => ?_, ?_⟩, ?_⟩
        · have hij : i < j := by simpa using (List.mem_filter.1 hj).2
          exact List.Nodup.map_on (fun k₁ hk1 k₂ hk2 heq => by
            have h1 : j < k₁ := by simpa using (List.mem_filter.1 hk1).2
            have h2 : j < k₂ := by simpa using (List.mem_filter.1 hk2).2
            have hset := (hkey3 (ne_of_lt hij) (ne_of_lt (lt_trans hij h1)) (ne_of_lt h1)
              (ne_of_lt hij) (ne_of_lt (lt_trans hij h2)) (ne_of_lt h2) 1 (by simpa using heq)).2
            exact (htriple_eq hij h1 hij h2 hset).2.2) ((List.nodup_finRange c).filter _)
        · refine ((List.nodup_finRange c).filter _).imp_of_mem fun {j₁ j₂} hj1 hj2 hne u hm1 hm2 => ?_
          have h1 : i < j₁ := by simpa using (List.mem_filter.1 hj1).2
          have h2 : i < j₂ := by simpa using (List.mem_filter.1 hj2).2
          obtain ⟨k₁, hk1, he1⟩ := List.mem_map.1 hm1; obtain ⟨k₂, hk2, he2⟩ := List.mem_map.1 hm2
          have hk1' : j₁ < k₁ := by simpa using (List.mem_filter.1 hk1).2
          have hk2' : j₂ < k₂ := by simpa using (List.mem_filter.1 hk2).2
          have hset := (hkey3 (ne_of_lt h1) (ne_of_lt (lt_trans h1 hk1')) (ne_of_lt hk1')
            (ne_of_lt h2) (ne_of_lt (lt_trans h2 hk2')) (ne_of_lt hk2') 1 (by simpa using he1.trans he2.symm)).2
          exact hne (htriple_eq h1 hk1' h2 hk2' hset).2.1
        · refine (List.nodup_finRange c).imp_of_mem fun {i₁ i₂} _ _ hne u hm1 hm2 => ?_
          simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hm1 hm2
          obtain ⟨j₁, h1a, k₁, h1b, he1⟩ := hm1; obtain ⟨j₂, h2a, k₂, h2b, he2⟩ := hm2
          have hset := (hkey3 (ne_of_lt h1a) (ne_of_lt (lt_trans h1a h1b)) (ne_of_lt h1b)
            (ne_of_lt h2a) (ne_of_lt (lt_trans h2a h2b)) (ne_of_lt h2b) 1 (by simpa using he1.trans he2.symm)).2
          exact hne (htriple_eq h1a h1b h2a h2b hset).1
      · have hlen := list_flatMap_length_le_mul (List.finRange c)
          (fun i => ((List.finRange c).filter fun j => decide (i < j)).flatMap fun j =>
            ((List.finRange c).filter fun k => decide (j < k)).map fun k => rootVecA 3 c i j + rootVecA 3 c i k) (c * c)
          (fun i _ => (list_flatMap_length_le_mul ((List.finRange c).filter fun j => decide (i < j))
            (fun j => ((List.finRange c).filter fun k => decide (j < k)).map fun k => rootVecA 3 c i j + rootVecA 3 c i k) c
            (fun j _ => by rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp))).trans
              (Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans (by simp))))
        rw [List.length_finRange] at hlen; nlinarith
      · intro u hu h0; obtain ⟨i, j, k, hij, hjk, rfl⟩ := (hmem u).1 hu
        have h0' : rootVecA 3 c i j + rootVecA 3 c i k = (0 : ZMod 3) • (rootVecA 3 c i j + rootVecA 3 c i k) := by
          rw [zero_smul]; exact h0
        have := (hkey3 (ne_of_lt hij) (ne_of_lt (lt_trans hij hjk)) (ne_of_lt hjk)
          (ne_of_lt hij) (ne_of_lt (lt_trans hij hjk)) (ne_of_lt hjk) 0 h0').1
        exact zero_ne_one this
      · intro σ u
        have hperm_in : ∀ (τ : Perm (Fin c)) (a b d : Fin c), a < b → b < d →
            ∃ a' b' d' : Fin c, a' < b' ∧ b' < d' ∧
              permActA 3 c τ (rootVecA 3 c a b + rootVecA 3 c a d) = rootVecA 3 c a' b' + rootVecA 3 c a' d' := by
          intro τ a b d hab hbd
          rw [permActA_add (by omega), permActA_rootVecA (by omega), permActA_rootVecA (by omega)]
          have h1 := τ.injective.ne (ne_of_lt hab); have h2 := τ.injective.ne (ne_of_lt (lt_trans hab hbd))
          have h3 := τ.injective.ne (ne_of_lt hbd)
          -- Sort `{τ a, τ b, τ d}` into `x < y < z`!
          let s := [τ a, τ b, τ d].mergeSort (· ≤ ·)
          -- Direct 6-case order split on `τ a, τ b, τ d`!
          have hsym_eq : ∀ x y z : Fin c, x ≠ y → x ≠ z → y ≠ z →
              ({x, y, z} : Finset (Fin c)) = {τ a, τ b, τ d} →
              rootVecA 3 c (τ a) (τ b) + rootVecA 3 c (τ a) (τ d) = rootVecA 3 c x y + rootVecA 3 c x z := by
            intro x y z hxy hxz hyz hset
            rw [hvec3_proj, hvec3_proj, hvec3_sym h1 h2 h3, hvec3_sym hxy hxz hyz]
            congr 1; funext t
            have hiff : (t = τ a ∨ t = τ b ∨ t = τ d) ↔ (t = x ∨ t = y ∨ t = z) := by
              have := congrArg (fun S : Finset (Fin c) => t ∈ S) hset.symm
              simpa [Finset.mem_insert, Finset.mem_singleton] using this
            simp [hiff]
          rcases lt_or_gt_of_ne h1 with h_ab | h_ba <;> rcases lt_or_gt_of_ne h2 with h_ad | h_da <;>
            rcases lt_or_gt_of_ne h3 with h_bd | h_db
          · exact ⟨τ a, τ b, τ d, h_ab, h_bd, rfl⟩
          · exact ⟨τ a, τ d, τ b, h_ad, h_db, hsym_eq _ _ _ (ne_of_lt h_ad) (ne_of_lt h_ab) (ne_of_lt h_db) (by ext t; simp; tauto)⟩
          · omega
          · exact ⟨τ d, τ a, τ b, h_da, h_ab, hsym_eq _ _ _ (ne_of_lt h_da) (ne_of_lt (lt_trans h_da h_ab)) (ne_of_lt h_ab) (by ext t; simp; tauto)⟩
          · exact ⟨τ b, τ a, τ d, h_ba, h_ad, hsym_eq _ _ _ (ne_of_lt h_ba) (ne_of_lt (lt_trans h_ba h_ad)) (ne_of_lt h_ad) (by ext t; simp; tauto)⟩
          · omega
          · exact ⟨τ b, τ d, τ a, h_bd, h_da, hsym_eq _ _ _ (ne_of_lt h_bd) (ne_of_lt h_ba) (ne_of_lt h_da) (by ext t; simp; tauto)⟩
          · exact ⟨τ d, τ b, τ a, h_db, h_ba, hsym_eq _ _ _ (ne_of_lt h_db) (ne_of_lt h_da) (ne_of_lt h_ba) (by ext t; simp; tauto)⟩
        rw [hmem u, hmem (permActA 3 c σ u)]
        constructor
        · rintro ⟨i, j, k, hij, hjk, rfl⟩; exact hperm_in σ i j k hij hjk
        · rintro ⟨i, j, k, hij, hjk, h⟩
          obtain ⟨a', b', d', h1, h2, h3⟩ := hperm_in σ⁻¹ i j k hij hjk
          refine ⟨a', b', d', h1, h2, ?_⟩
          rw [← permActA_one (by omega) u, ← inv_mul_cancel σ, permActA_mul (by omega), h, h3]
      · intro u₁ u₂ r hu₁ hu₂ heq
        obtain ⟨i₁, j₁, k₁, h1a, h1b, rfl⟩ := (hmem u₁).1 hu₁
        obtain ⟨i₂, j₂, k₂, h2a, h2b, rfl⟩ := (hmem u₂).1 hu₂
        have hr1 := (hkey3 (ne_of_lt h1a) (ne_of_lt (lt_trans h1a h1b)) (ne_of_lt h1b)
          (ne_of_lt h2a) (ne_of_lt (lt_trans h2a h2b)) (ne_of_lt h2b) r heq).1
        exact ⟨hr1, by simpa [hr1] using heq⟩
    · rw [if_neg hp3']
      have hp5 : 5 ≤ p := by
        have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp_prime (by decide)
        omega
      have h2ne0 : (2 : ZMod p) ≠ 0 := fun h => by
        have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)); omega
      have h3ne0 : (3 : ZMod p) ≠ 0 := fun h => by
        have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 3 p).1 (by simpa using h)); omega
      have h2ne_neg1 : (2 : ZMod p) ≠ -1 := fun h => h3ne0 (by linear_combination h)
      have hkey5 : ∀ {i₁ j₁ k₁ i₂ j₂ k₂ : Fin c} (_ : i₁ ≠ j₁) (_ : i₁ ≠ k₁) (_ : j₁ < k₁)
          (_ : i₂ ≠ j₂) (_ : i₂ ≠ k₂) (_ : j₂ < k₂) (r : ZMod p),
          rootVecA p c i₁ j₁ + rootVecA p c i₁ k₁ = r • (rootVecA p c i₂ j₂ + rootVecA p c i₂ k₂) →
          r = 1 ∧ i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ := by
        intro i₁ j₁ k₁ i₂ j₂ k₂ h11 h12 h13 h21 h22 h23 r heq
        rw [hvec3_proj, hvec3_proj] at heq
        have hv := hlift_eq (vec3 i₁ j₁ k₁) (vec3 i₂ j₂ k₂) r (hvec3_sum _ _ _) (hvec3_sum _ _ _)
          (hex_zero _ _ _ _ _ _) heq
        have hval1 : ∀ t : Fin c, vec3 i₁ j₁ k₁ t =
            if t = i₁ then (2 : ZMod p) else if t = j₁ ∨ t = k₁ then -1 else 0 := fun t => by
          dsimp only [vec3]
          by_cases h1 : t = i₁
          · subst h1; simp [h11, h12]
          · by_cases h2 : t = j₁
            · subst h2; simp [h1, ne_of_lt h13]
            · by_cases h3 : t = k₁
              · subst h3; simp [h1, h2]
              · simp [h1, h2, h3]
        have hval2 : ∀ t : Fin c, vec3 i₂ j₂ k₂ t =
            if t = i₂ then (2 : ZMod p) else if t = j₂ ∨ t = k₂ then -1 else 0 := fun t => by
          dsimp only [vec3]
          by_cases h1 : t = i₂
          · subst h1; simp [h21, h22]
          · by_cases h2 : t = j₂
            · subst h2; simp [h1, ne_of_lt h23]
            · by_cases h3 : t = k₂
              · subst h3; simp [h1, h2]
              · simp [h1, h2, h3]
        have hr0 : r ≠ 0 := fun h0 => by
          have := congrFun hv i₁; rw [hval1, h0] at this; simp at this; exact h2ne0 this
        -- Support equality `{i₁, j₁, k₁} = {i₂, j₂, k₂}`!
        have hsupp : ∀ t : Fin c, (t = i₁ ∨ t = j₁ ∨ t = k₁) ↔ (t = i₂ ∨ t = j₂ ∨ t = k₂) := fun t => by
          have ht := congrFun hv t
          simp only [Pi.smul_apply, smul_eq_mul] at ht
          rw [hval1, hval2] at ht
          have hnz : ∀ a b d : Fin c, (if t = a then (2 : ZMod p) else if t = b ∨ t = d then -1 else 0) ≠ 0 ↔
              (t = a ∨ t = b ∨ t = d) := fun a b d => by
            by_cases h1 : t = a
            · simp [h1, h2ne0]
            · by_cases h2 : t = b ∨ t = d
              · simp [h1, h2]
              · simp [h1, h2]
          rw [← hnz i₁ j₁ k₁, ← hnz i₂ j₂ k₂, ht, mul_ne_zero_iff]; exact ⟨fun h => h.2, fun h => ⟨hr0, h⟩⟩
        have hi_eq : i₁ = i₂ := by
          by_contra hne
          have hm1 := (hsupp i₁).1 (Or.inl rfl)
          have hm2 := (hsupp i₂).2 (Or.inl rfl)
          have e1 := congrFun hv i₁; simp only [Pi.smul_apply, smul_eq_mul] at e1; rw [hval1, hval2] at e1
          simp only [↓reduceIte, hne, hm1.resolve_left hne] at e1
          have e2 := congrFun hv i₂; simp only [Pi.smul_apply, smul_eq_mul] at e2; rw [hval1, hval2] at e2
          simp only [↓reduceIte, Ne.symm hne, hm2.resolve_left (Ne.symm hne)] at e2
          exact h3ne0 (by linear_combination 2 * e1 + e2)
        subst hi_eq
        have hr1 : r = 1 := by
          have e1 := congrFun hv i₁; simp only [Pi.smul_apply, smul_eq_mul] at e1; rw [hval1, hval2] at e1
          simp only [↓reduceIte] at e1
          exact mul_right_cancel₀ h2ne0 (by linear_combination -e1)
        subst hr1
        have hjk_set : ({j₁, k₁} : Finset (Fin c)) = {j₂, k₂} := by
          ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases hti : t = i₁
          · subst hti; simp [h11, h12, h21, h22]
          · have hst := hsupp t; simp only [hti, false_or] at hst; exact hst
        have hj1 : j₁ = j₂ := by
          have hm1 : j₁ ∈ ({j₂, k₂} : Finset (Fin c)) := hjk_set ▸ by simp
          have hm2 : j₂ ∈ ({j₁, k₁} : Finset (Fin c)) := hjk_set.symm ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2; omega
        subst hj1
        have hk1 : k₁ = k₂ := by
          have hm1 : k₁ ∈ ({j₁, k₂} : Finset (Fin c)) := hjk_set ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm1; omega
        exact ⟨rfl, rfl, rfl, hk1⟩
      have hmem : ∀ u, u ∈ ((List.finRange c).flatMap fun i => ((List.finRange c).filter fun j => j != i).flatMap fun j =>
          ((List.finRange c).filter fun k => k != i && decide (j < k)).map fun k => rootVecA p c i j + rootVecA p c i k) ↔
          ∃ i j k : Fin c, i ≠ j ∧ i ≠ k ∧ j < k ∧ u = rootVecA p c i j + rootVecA p c i k := fun u => by
        simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
        constructor
        · rintro ⟨i, j, hji, k, ⟨hki, hjk⟩, h⟩; exact ⟨i, j, k, hji.symm, hki.symm, hjk, h.symm⟩
        · rintro ⟨i, j, k, hij, hik, hjk, h⟩; exact ⟨i, j, hij.symm, k, ⟨hik.symm, hjk⟩, h.symm⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · refine List.nodup_flatMap.2 ⟨fun i _ => List.nodup_flatMap.2 ⟨fun j hj => ?_, ?_⟩, ?_⟩
        · have hij : i ≠ j := (bne_iff_ne.1 (List.mem_filter.1 hj).2).symm
          exact List.Nodup.map_on (fun k₁ hk1 k₂ hk2 heq => by
            have hk1' := List.mem_filter.1 hk1; have hk2' := List.mem_filter.1 hk2
            simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hk1' hk2'
            exact (hkey5 hij hk1'.2.1.symm hk1'.2.2 hij hk2'.2.1.symm hk2'.2.2 1 (by simpa using heq)).2.2.2)
            ((List.nodup_finRange c).filter _)
        · refine ((List.nodup_finRange c).filter _).imp_of_mem fun {j₁ j₂} hj1 hj2 hne u hm1 hm2 => ?_
          have h1 : i ≠ j₁ := (bne_iff_ne.1 (List.mem_filter.1 hj1).2).symm
          have h2 : i ≠ j₂ := (bne_iff_ne.1 (List.mem_filter.1 hj2).2).symm
          obtain ⟨k₁, hk1, he1⟩ := List.mem_map.1 hm1; obtain ⟨k₂, hk2, he2⟩ := List.mem_map.1 hm2
          have hk1' := List.mem_filter.1 hk1; have hk2' := List.mem_filter.1 hk2
          simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hk1' hk2'
          exact hne (hkey5 h1 hk1'.2.1.symm hk1'.2.2 h2 hk2'.2.1.symm hk2'.2.2 1 (by simpa using he1.trans he2.symm)).2.2.1
        · refine (List.nodup_finRange c).imp_of_mem fun {i₁ i₂} _ _ hne u hm1 hm2 => ?_
          simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
            Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hm1 hm2
          obtain ⟨j₁, hj1, k₁, ⟨hk1a, hk1b⟩, he1⟩ := hm1
          obtain ⟨j₂, hj2, k₂, ⟨hk2a, hk2b⟩, he2⟩ := hm2
          exact hne (hkey5 hj1.symm hk1a.symm hk1b hj2.symm hk2a.symm hk2b 1 (by simpa using he1.trans he2.symm)).2.1
      · have hlen := list_flatMap_length_le_mul (List.finRange c)
          (fun i => ((List.finRange c).filter fun j => j != i).flatMap fun j =>
            ((List.finRange c).filter fun k => k != i && decide (j < k)).map fun k => rootVecA p c i j + rootVecA p c i k) (c * c)
          (fun i _ => (list_flatMap_length_le_mul ((List.finRange c).filter fun j => j != i)
            (fun j => ((List.finRange c).filter fun k => k != i && decide (j < k)).map fun k => rootVecA p c i j + rootVecA p c i k) c
            (fun j _ => by rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp))).trans
              (Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans (by simp))))
        rw [List.length_finRange] at hlen; nlinarith
      · intro u hu h0; obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := (hmem u).1 hu
        have h0' : rootVecA p c i j + rootVecA p c i k = (0 : ZMod p) • (rootVecA p c i j + rootVecA p c i k) := by
          rw [zero_smul]; exact h0
        exact zero_ne_one (hkey5 hij hik hjk hij hik hjk 0 h0').1
      · intro σ u; rw [hmem u, hmem (permActA p c σ u)]
        constructor
        · rintro ⟨i, j, k, hij, hik, hjk, rfl⟩
          rw [permActA_add (by omega), permActA_rootVecA (by omega), permActA_rootVecA (by omega)]
          rcases lt_or_gt_of_ne (σ.injective.ne (ne_of_lt hjk)) with h | h
          · exact ⟨σ i, σ j, σ k, σ.injective.ne hij, σ.injective.ne hik, h, rfl⟩
          · exact ⟨σ i, σ k, σ j, σ.injective.ne hik, σ.injective.ne hij, h, add_comm _ _⟩
        · rintro ⟨i, j, k, hij, hik, hjk, h⟩
          have hu : u = rootVecA p c (σ⁻¹ i) (σ⁻¹ j) + rootVecA p c (σ⁻¹ i) (σ⁻¹ k) := by
            rw [← permActA_one (by omega) u, ← inv_mul_cancel σ, permActA_mul (by omega), h,
              permActA_add (by omega), permActA_rootVecA (by omega), permActA_rootVecA (by omega)]
          rcases lt_or_gt_of_ne (σ⁻¹.injective.ne (ne_of_lt hjk)) with h' | h'
          · exact ⟨σ⁻¹ i, σ⁻¹ j, σ⁻¹ k, σ⁻¹.injective.ne hij, σ⁻¹.injective.ne hik, h', hu⟩
          · exact ⟨σ⁻¹ i, σ⁻¹ k, σ⁻¹ j, σ⁻¹.injective.ne hik, σ⁻¹.injective.ne hij, h', hu.trans (add_comm _ _)⟩
      · intro u₁ u₂ r hu₁ hu₂ heq
        obtain ⟨i₁, j₁, k₁, h1a, h1b, h1c, rfl⟩ := (hmem u₁).1 hu₁
        obtain ⟨i₂, j₂, k₂, h2a, h2b, h2c, rfl⟩ := (hmem u₂).1 hu₂
        have hr1 := (hkey5 h1a h1b h1c h2a h2b h2c r heq).1
        exact ⟨hr1, by simpa [hr1] using heq⟩

/-- `orbitA(w) := (asymOrbitA p c).map (tensorVec · w)` is `Nodup` and distinguishes all `w₁ ≠ w₂ ≠ 0`. -/
lemma orbitA_inj {p c b : ℕ} [Fact p.Prime] (hc : 10 ≤ c) (hb : 1 ≤ b) :
    (∀ w : Fin b → ZMod p, w ≠ 0 →
      ((asymOrbitA p c).map fun u => tensorVec p (altDim p c) b u w).Nodup) ∧
    (∀ w₁ w₂ : Fin b → ZMod p, w₁ ≠ 0 → w₂ ≠ 0 → w₁ ≠ w₂ →
      ∃ v ∈ (asymOrbitA p c).map fun u => tensorVec p (altDim p c) b u w₁,
        v ∉ (asymOrbitA p c).map fun u => tensorVec p (altDim p c) b u w₂) := by
  obtain ⟨hnd, _, hnz, _, hscal⟩ := asymOrbitA_spec (p := p) (c := c) hc
  have hten_inj : ∀ {u₁ u₂ : Fin (altDim p c) → ZMod p} {w₁ w₂ : Fin b → ZMod p},
      u₁ ≠ 0 → w₁ ≠ 0 → w₂ ≠ 0 →
      tensorVec p (altDim p c) b u₁ w₁ = tensorVec p (altDim p c) b u₂ w₂ →
      ∃ r : ZMod p, r ≠ 0 ∧ u₁ = r • u₂ ∧ w₂ = r • w₁ := by
    intro u₁ u₂ w₁ w₂ hu1 hw1 hw2 heq
    obtain ⟨i0, hi0⟩ : ∃ i0, u₁ i0 ≠ 0 := by by_contra h; push_neg at h; exact hu1 (funext h)
    obtain ⟨j0, hj0⟩ : ∃ j0, w₁ j0 ≠ 0 := by by_contra h; push_neg at h; exact hw1 (funext h)
    have hmat : ∀ i j, u₁ i * w₁ j = u₂ i * w₂ j := fun i j => by
      have := congrFun (congrArg (vecToMat p (altDim p c) b) heq) i
      have h := congrFun this j
      simp only [tensorVec, vecToMat_matToVec hb] at h; exact h
    have hu2_i0 : u₂ i0 ≠ 0 := fun h0 => by
      have := hmat i0 j0; rw [h0, zero_mul] at this; exact mul_ne_zero hi0 hj0 this
    let r : ZMod p := u₁ i0 * (u₂ i0)⁻¹
    have hr0 : r ≠ 0 := mul_ne_zero hi0 (inv_ne_zero hu2_i0)
    have hw_eq : w₂ = r • w₁ := funext fun j => by
      simp only [Pi.smul_apply, smul_eq_mul, r]
      have h := hmat i0 j
      calc w₂ j = (u₂ i0)⁻¹ * (u₂ i0 * w₂ j) := by rw [← mul_assoc, inv_mul_cancel₀ hu2_i0, one_mul]
        _ = (u₂ i0)⁻¹ * (u₁ i0 * w₁ j) := by rw [h]
        _ = u₁ i0 * (u₂ i0)⁻¹ * w₁ j := by ring
    have hu_eq : u₁ = r • u₂ := funext fun i => by
      simp only [Pi.smul_apply, smul_eq_mul]
      have h := hmat i j0
      rw [hw_eq, Pi.smul_apply, smul_eq_mul] at h
      have : (u₁ i - r * u₂ i) * w₁ j0 = 0 := by linear_combination h
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hj0)
    exact ⟨r, hr0, hu_eq, hw_eq⟩
  refine ⟨fun w hw => List.Nodup.map_on (fun u₁ hu1 u₂ hu2 heq => ?_) hnd, fun w₁ w₂ hw1 hw2 hne => ?_⟩
  · obtain ⟨r, _, hu_eq, hw_eq⟩ := hten_inj (hnz u₁ hu1) hw hw heq
    exact (hscal u₁ u₂ r hu1 hu2 hu_eq).2
  · -- Pick any `u₁ ∈ asymOrbitA p c`!
    have hne_orb : asymOrbitA p c ≠ [] := by
      unfold asymOrbitA; split_ifs
      · exact List.ne_nil_of_mem (List.mem_flatMap.2 ⟨⟨0, by omega⟩, List.mem_finRange _,
          List.mem_map.2 ⟨⟨1, by omega⟩, List.mem_filter.2 ⟨List.mem_finRange _, by simp [Fin.lt_def]⟩, rfl⟩⟩)
      · exact List.ne_nil_of_mem (List.mem_flatMap.2 ⟨⟨0, by omega⟩, List.mem_finRange _,
          List.mem_flatMap.2 ⟨⟨1, by omega⟩, List.mem_filter.2 ⟨List.mem_finRange _, by simp [Fin.lt_def]⟩,
            List.mem_map.2 ⟨⟨2, by omega⟩, List.mem_filter.2 ⟨List.mem_finRange _, by simp [Fin.lt_def]⟩, rfl⟩⟩⟩)
      · exact List.ne_nil_of_mem (List.mem_flatMap.2 ⟨⟨0, by omega⟩, List.mem_finRange _,
          List.mem_flatMap.2 ⟨⟨1, by omega⟩, List.mem_filter.2 ⟨List.mem_finRange _, by simp [Fin.ext_iff]⟩,
            List.mem_map.2 ⟨⟨2, by omega⟩, List.mem_filter.2 ⟨List.mem_finRange _, by simp [Fin.ext_iff, Fin.lt_def]⟩, rfl⟩⟩⟩)
    obtain ⟨u₁, hu₁⟩ := List.exists_mem_of_ne_nil _ hne_orb
    refine ⟨tensorVec p (altDim p c) b u₁ w₁, List.mem_map.2 ⟨u₁, hu₁, rfl⟩, fun hm => ?_⟩
    obtain ⟨u₂, hu₂, heq⟩ := List.mem_map.1 hm
    obtain ⟨r, _, hu_eq, hw_eq⟩ := hten_inj (hnz u₁ hu₁) hw1 hw2 heq.symm
    have hr1 := (hscal u₁ u₂ r hu₁ hu₂ hu_eq).1
    exact hne (by simpa [hr1] using hw_eq.symm)

/-- Properties of `outerPairs p b hp`: index `0` is `(false, (I, I))`, `Nodup`, every entry has
inverse matrix pair, every invertible `T` appears, and length `≤ 2 * p ^ (b^2)`. -/
lemma outerPairs_spec {p b : ℕ} [Fact p.Prime] (hp : 2 ≤ p) (hb : 1 ≤ b) :
    let ops := outerPairs p b hp
    0 < ops.length ∧
    ops.length ≤ 2 * p ^ (b ^ 2) ∧
    ops.head? = some (false, (idMatZMod p b, idMatZMod p b)) ∧
    (ops.map fun pr => (pr.1, pr.2.1)).Nodup ∧
    (∀ pr ∈ ops, isIdMatZMod p b (matMulZMod p b pr.2.1 pr.2.2) = true ∧
                 isIdMatZMod p b (matMulZMod p b pr.2.2 pr.2.1) = true) ∧
    (∀ (ε : Bool) (T Tinv : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T Tinv) = true →
      isIdMatZMod p b (matMulZMod p b Tinv T) = true →
      ∃ Tinv', (ε, (T, Tinv')) ∈ ops ∧ Tinv' = Tinv) := by
  have hid_ok : isIdMatZMod p b (matMulZMod p b (idMatZMod p b) (idMatZMod p b)) = true := by
    simp only [isIdMatZMod, List.all_eq_true, List.mem_finRange, true_imp_iff, decide_eq_true_eq]
    intro i j; simp only [matMulZMod, idMatZMod]; rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hinv_uniq : ∀ (T T₁ T₂ : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T T₁) = true →
      isIdMatZMod p b (matMulZMod p b T₂ T) = true → T₁ = T₂ := by
    intro T T₁ T₂ h1 h2
    have hm1 : matMulZMod p b T T₁ = idMatZMod p b := funext fun i => funext fun j => by
      simpa [idMatZMod] using List.all_eq_true.1 (List.all_eq_true.1 h1 i (List.mem_finRange i)) j (List.mem_finRange j)
    have hm2 : matMulZMod p b T₂ T = idMatZMod p b := funext fun i => funext fun j => by
      simpa [idMatZMod] using List.all_eq_true.1 (List.all_eq_true.1 h2 i (List.mem_finRange i)) j (List.mem_finRange j)
    have hassoc : ∀ A B C : Fin b → Fin b → ZMod p,
        matMulZMod p b (matMulZMod p b A B) C = matMulZMod p b A (matMulZMod p b B C) := fun A B C =>
      funext fun i => funext fun j => by
        simp only [matMulZMod, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have hid_l : ∀ A, matMulZMod p b (idMatZMod p b) A = A := fun A => funext fun i => funext fun j => by
      simp only [matMulZMod, idMatZMod]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hid_r : ∀ A, matMulZMod p b A (idMatZMod p b) = A := fun A => funext fun i => funext fun j => by
      simp only [matMulZMod, idMatZMod]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    calc T₁ = matMulZMod p b (idMatZMod p b) T₁ := (hid_l T₁).symm
      _ = matMulZMod p b (matMulZMod p b T₂ T) T₁ := by rw [hm2]
      _ = matMulZMod p b T₂ (matMulZMod p b T T₁) := hassoc T₂ T T₁
      _ = T₂ := by rw [hm1, hid_r]
  have hall_nd : ((allGLB p b hp).map Prod.fst).Nodup := by
    unfold allGLB
    have hfin_nd : (((List.finRange (p ^ (b * b))).map (finToMatZMod p b hp))).Nodup := by
      refine List.Nodup.map (fun i₁ i₂ h => ?_) (List.nodup_finRange _)
      have h1 : matToVec p b b (finToMatZMod p b hp i₁) = matToVec p b b (finToMatZMod p b hp i₂) := by rw [h]
      simp only [finToMatZMod, matToVec_vecToMat hb] at h1
      exact (zvecEquivFin p (b * b) hp).symm.injective h1
    let fn : (Fin b → Fin b → ZMod p) → Option ((Fin b → Fin b → ZMod p) × (Fin b → Fin b → ZMod p)) :=
      fun M => match ((List.finRange (p ^ (b * b))).map (finToMatZMod p b hp)).find?
          (fun N => isIdMatZMod p b (matMulZMod p b M N) && isIdMatZMod p b (matMulZMod p b N M)) with
        | some N => some (M, N) | none => none
    have hfn_fst : ∀ M pr, fn M = some pr → pr.1 = M := fun M pr hf => by
      dsimp only [fn] at hf
      cases h : ((List.finRange (p ^ (b * b))).map (finToMatZMod p b hp)).find?
          (fun N => isIdMatZMod p b (matMulZMod p b M N) && isIdMatZMod p b (matMulZMod p b N M)) with
      | none => rw [h] at hf; cases hf
      | some N => rw [h] at hf; rcases Option.some.inj hf with rfl; rfl
    have hsub : ∀ l : List (Fin b → Fin b → ZMod p), l.Nodup → ((l.filterMap fn).map Prod.fst).Nodup := fun l hl => by
      induction l with
      | nil => simp
      | cons x xs ih =>
        obtain ⟨hx, hxs⟩ := List.nodup_cons.1 hl
        rw [List.filterMap_cons]
        cases hfx : fn x with
        | none => exact ih hxs
        | some pr =>
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => hx ?_, ih hxs⟩
          have hpr1 : pr.1 = x := hfn_fst x pr hfx
          rw [hpr1] at hm
          simp only [List.mem_map, List.mem_filterMap] at hm
          obtain ⟨q, ⟨M', hM', hfq⟩, hq1⟩ := hm
          have hqM : q.1 = M' := hfn_fst M' q hfq
          rw [← hq1, hqM]; exact hM'
    exact hsub _ hfin_nd
  have hidF_nd : ((allGLBIdFirst p b hp).map Prod.fst).Nodup := by
    simp only [allGLBIdFirst, List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ?_⟩
    · simp only [List.mem_map, List.mem_filter, Bool.not_eq_true'] at hm
      obtain ⟨pr, ⟨_, hni⟩, hfst⟩ := hm
      have his : isIdMatZMod p b pr.1 = true := by
        rw [hfst]; simp [isIdMatZMod, idMatZMod]
      rw [his] at hni; cases hni
    · have hmap : (((allGLB p b hp).filter fun pr => !isIdMatZMod p b pr.1).map Prod.fst) =
          ((allGLB p b hp).map Prod.fst).filter fun M => !isIdMatZMod p b M := by
        rw [List.filter_map]; rfl
      rw [hmap]; exact hall_nd.filter _
  have hidF_len : (allGLBIdFirst p b hp).length ≤ p ^ (b ^ 2) := by
    have hcard_le : ((allGLBIdFirst p b hp).map Prod.fst).length ≤ Fintype.card (Fin b → Fin b → ZMod p) := by
      rw [← List.toFinset_card_of_nodup hidF_nd]
      exact Finset.card_le_univ _
    rw [List.length_map, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul, ← pow_two] at hcard_le
    exact hcard_le
  have hall_inv : ∀ M N, (M, N) ∈ allGLB p b hp →
      isIdMatZMod p b (matMulZMod p b M N) = true ∧ isIdMatZMod p b (matMulZMod p b N M) = true := by
    intro M N hmem
    simp only [allGLB, List.mem_filterMap] at hmem
    obtain ⟨M', _, hf⟩ := hmem
    split at hf
    · rename_i N' hfind
      rcases Option.some.inj hf with ⟨rfl, rfl⟩
      simpa [Bool.and_eq_true] using List.find?_some hfind
    · cases hf
  dsimp only
  refine ⟨by simp [outerPairs, allGLBIdFirst], ?_, by simp [outerPairs, allGLBIdFirst], ?_, ?_, ?_⟩
  · simp only [outerPairs, List.length_append, List.length_map]; omega
  · simp only [outerPairs, List.map_append, List.map_map]
    refine List.nodup_append.2 ⟨?_, ?_, fun x hx y hy heq => ?_⟩
    · rw [show (fun x => (x.1, x.2.1)) ∘ (fun pr => (false, pr)) = (fun M => (false, M)) ∘ Prod.fst from rfl,
        ← List.map_map]
      exact hidF_nd.map (fun _ _ h => (Prod.mk.inj h).2)
    · rw [show (fun x => (x.1, x.2.1)) ∘ (fun pr => (true, pr)) = (fun M => (true, M)) ∘ Prod.fst from rfl,
        ← List.map_map]
      exact hidF_nd.map (fun _ _ h => (Prod.mk.inj h).2)
    · simp only [List.mem_map, Function.comp_apply] at hx hy
      obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, rfl⟩ := hy
      have hf : false = true := congrArg Prod.fst heq
      cases hf
  · intro pr hpr
    simp only [outerPairs, List.mem_append, List.mem_map, allGLBIdFirst, List.mem_cons, List.mem_filter] at hpr
    rcases hpr with ⟨q, rfl | ⟨hq, _⟩, rfl⟩ | ⟨q, rfl | ⟨hq, _⟩, rfl⟩
    · exact ⟨hid_ok, hid_ok⟩
    · exact hall_inv q.1 q.2 hq
    · exact ⟨hid_ok, hid_ok⟩
    · exact hall_inv q.1 q.2 hq
  · intro ε T Tinv h1 h2
    have hmem_idF : ∃ Tinv', (T, Tinv') ∈ allGLBIdFirst p b hp ∧ Tinv' = Tinv := by
      by_cases his : isIdMatZMod p b T = true
      · have hT_eq : T = idMatZMod p b := funext fun i => funext fun j => by
          simpa [idMatZMod] using List.all_eq_true.1 (List.all_eq_true.1 his i (List.mem_finRange i)) j (List.mem_finRange j)
        subst hT_eq
        exact ⟨idMatZMod p b, List.mem_cons_self, hinv_uniq _ _ _ hid_ok h2⟩
      · obtain ⟨Tinv', hmem⟩ := (mem_allGLB_iff hp hb T).2 ⟨Tinv, h1, h2⟩
        have h1' := (hall_inv T Tinv' hmem).1
        refine ⟨Tinv', List.mem_cons_of_mem _ (List.mem_filter.2 ⟨hmem, by simp [his]⟩), hinv_uniq T Tinv' Tinv h1' h2⟩
    obtain ⟨Tinv', hm, heq⟩ := hmem_idF
    cases ε
    · exact ⟨Tinv', List.mem_append_left _ (List.mem_map.2 ⟨(T, Tinv'), hm, rfl⟩), heq⟩
    · exact ⟨Tinv', List.mem_append_right _ (List.mem_map.2 ⟨(T, Tinv'), hm, rfl⟩), heq⟩

/-- Vandermonde sign identity for `deltaASExpr`: permuting `η_i ↦ η_{σ i}` multiplies by `Perm.sign σ`. -/
lemma prod_lt_sub_perm {c : ℕ} (σ : Perm (Fin c)) (x : Fin c → ℂ) :
    ((List.finRange c).flatMap fun i =>
      ((List.finRange c).filter fun j => decide (i < j)).map fun j => x (σ j) - x (σ i)).prod =
    (Perm.sign σ : ℂ) *
      ((List.finRange c).flatMap fun i =>
        ((List.finRange c).filter fun j => decide (i < j)).map fun j => x j - x i).prod := by
  have hprod_fm : ∀ (l : List (Fin c)) (g : Fin c → List ℂ),
      (l.flatMap g).prod = (l.map fun a => (g a).prod).prod := fun l g => by
    induction l with
    | nil => simp
    | cons a t ih => simp [List.flatMap_cons, List.prod_append, ih]
  have hprod_eq : ∀ y : Fin c → ℂ,
      ((List.finRange c).flatMap fun i =>
        ((List.finRange c).filter fun j => decide (i < j)).map fun j => y j - y i).prod =
      Matrix.det (Matrix.vandermonde y) := fun y => by
    rw [Matrix.det_vandermonde, hprod_fm]
    have h1 : ∀ (l : List (Fin c)) (g : Fin c → ℂ), l.Nodup → (l.map g).prod = ∏ a ∈ l.toFinset, g a := fun l g hl => by
      induction l with
      | nil => simp
      | cons a t ih =>
        obtain ⟨ha, ht⟩ := List.nodup_cons.1 hl
        rw [List.map_cons, List.prod_cons, List.toFinset_cons, Finset.prod_insert (by simpa using ha), ih ht]
    rw [h1 (List.finRange c) _ (List.nodup_finRange c)]
    have huniv : (List.finRange c).toFinset = Finset.univ := by ext i; simp
    rw [huniv]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [h1 _ _ ((List.nodup_finRange c).filter _)]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext j; simp [Finset.mem_Ioi]
  change ((List.finRange c).flatMap fun i =>
      ((List.finRange c).filter fun j => decide (i < j)).map fun j => (x ∘ σ) j - (x ∘ σ) i).prod = _
  rw [hprod_eq (x ∘ σ), hprod_eq x]
  have hsub : Matrix.vandermonde (x ∘ σ) = (Matrix.vandermonde x).submatrix σ id := rfl
  rw [hsub, Matrix.det_permute]

/-- `SExpr` measure bounds for `etaSExpr`, `deltaASExpr`, `sigSExpr`, and `outerSLPE` (all polynomial
in `c + bitLen d₀ + bitLen d₁ + bitLen lam`). -/
lemma outerSLPE_meas_le {n p c b : ℕ} [Fact p.Prime] (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
    (hpb : p ^ b < c) (φ_inv : Fin (p ^ (altDim p c * b)) → Fin n) (d₀ d₁ lam : ℤ)
    (ε : Bool) (T : Fin b → Fin b → ZMod p) :
    (etaSExpr p c b hp φ_inv d₀ ⟨0, by omega⟩).meas ≤ c ^ 2 * (bitLen d₀ + 8) + 4 ∧
    (∀ i : Fin c, (etaSExpr p c b hp φ_inv d₀ i).meas ≤ c ^ 2 * (bitLen d₀ + 8) + 4) ∧
    (deltaASExpr p c b hp φ_inv d₀).meas ≤ c ^ 2 * (2 * (c ^ 2 * (bitLen d₀ + 8) + 4) + 4) + 4 ∧
    (∀ w : Fin b → ZMod p, (sigSExpr p c b hp φ_inv d₁ w).meas ≤ c ^ 3 * (bitLen d₁ + 8) + 4) ∧
    (outerSLPE p c b hp φ_inv d₀ d₁ lam ε T).meas ≤
      (c ^ 2 * (2 * (c ^ 2 * (bitLen d₀ + 8) + 4) + 4) + 12) +
      b * ((b + 1) * (bitLen lam + 2) + (c ^ 3 * (bitLen d₁ + 8) + 4) + 8) + 12 := by
  have heta : ∀ i : Fin c, (etaSExpr p c b hp φ_inv d₀ i).meas ≤ c ^ 2 * (bitLen d₀ + 8) + 4 := fun i => by
    unfold etaSExpr
    have hst_len : (starVecs p c b hp i).length ≤ c ^ 2 := by
      have h1 := (starVecs_spec hp (by omega) hb).2.1 i
      nlinarith
    refine (SExpr.meas_prodE_le _ (bitLen d₀ + 6) fun e he => ?_).trans ?_
    · obtain ⟨v, _, rfl⟩ := List.mem_map.1 he
      have h1 := SExpr.meas_sub_le (.const d₀ : SExpr n) (.var (φ_inv (zvecEquivFin p (altDim p c * b) hp v)))
      rw [SExpr.meas_const, SExpr.meas_var] at h1; omega
    · rw [List.length_map]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hst_len) 4
  have hdelta : (deltaASExpr p c b hp φ_inv d₀).meas ≤ c ^ 2 * (2 * (c ^ 2 * (bitLen d₀ + 8) + 4) + 4) + 4 := by
    unfold deltaASExpr
    have hlen : ((List.finRange c).flatMap fun i =>
        ((List.finRange c).filter fun j => decide (i < j)).map fun j =>
          SExpr.sub (etaSExpr p c b hp φ_inv d₀ j) (etaSExpr p c b hp φ_inv d₀ i)).length ≤ c ^ 2 := by
      rw [List.length_flatMap]
      have h1 : ∀ i ∈ List.finRange c, (((List.finRange c).filter fun j => decide (i < j)).map
          fun j => SExpr.sub (etaSExpr p c b hp φ_inv d₀ j) (etaSExpr p c b hp φ_inv d₀ i)).length ≤ c := fun i _ => by
        rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp)
      calc ((List.finRange c).map fun i => (((List.finRange c).filter fun j => decide (i < j)).map
              fun j => SExpr.sub (etaSExpr p c b hp φ_inv d₀ j) (etaSExpr p c b hp φ_inv d₀ i)).length).sum
          ≤ (List.finRange c).length * c := list_sum_map_le_mul _ _ c h1
        _ = c ^ 2 := by simp [pow_two]
    refine (SExpr.meas_prodE_le _ (2 * (c ^ 2 * (bitLen d₀ + 8) + 4) + 2) fun e he => ?_).trans ?_
    · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at he
      obtain ⟨i, j, _, rfl⟩ := he
      have h1 := SExpr.meas_sub_le (etaSExpr p c b hp φ_inv d₀ j) (etaSExpr p c b hp φ_inv d₀ i)
      have := heta j; have := heta i; omega
    · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) 4
  have hsig : ∀ w : Fin b → ZMod p, (sigSExpr p c b hp φ_inv d₁ w).meas ≤ c ^ 3 * (bitLen d₁ + 8) + 4 := fun w => by
    unfold sigSExpr
    have hlen : (asymOrbitA p c).length ≤ c ^ 3 := (asymOrbitA_spec hc).2.1
    refine (SExpr.meas_prodE_le _ (bitLen d₁ + 6) fun e he => ?_).trans ?_
    · obtain ⟨u, _, rfl⟩ := List.mem_map.1 he
      have h1 := SExpr.meas_sub_le (.const d₁ : SExpr n)
        (.var (φ_inv (zvecEquivFin p (altDim p c * b) hp (tensorVec p (altDim p c) b u w))))
      rw [SExpr.meas_const, SExpr.meas_var] at h1; omega
    · rw [List.length_map]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) 4
  refine ⟨heta _, heta, hdelta, hsig, ?_⟩
  unfold outerSLPE
  have hadd := SExpr.meas_add_le
    (.mul (if ε then .const (-1) else .const 1) (deltaASExpr p c b hp φ_inv d₀))
    (SExpr.sumE ((List.finRange b).map fun k => .mul (.const (lam ^ (k.1 + 1))) (sigSExpr p c b hp φ_inv d₁ (fun j => T j k))))
  have htermA : (SExpr.mul (if ε then .const (-1) else .const 1) (deltaASExpr p c b hp φ_inv d₀)).meas ≤
      (c ^ 2 * (2 * (c ^ 2 * (bitLen d₀ + 8) + 4) + 4) + 4) + 5 := by
    have h1 := SExpr.meas_mul_le (if ε then (.const (-1) : SExpr n) else .const 1) (deltaASExpr p c b hp φ_inv d₀)
    have hsgn : (if ε then (.const (-1) : SExpr n) else .const 1).meas ≤ 4 := by
      cases ε <;> simp [SExpr.meas_const, bitLen]
    omega
  have hbitPow : ∀ k : ℕ, bitLen (lam ^ k) ≤ k * (bitLen lam + 1) + 2 := fun k => by
    induction k with
    | zero => simp [bitLen]
    | succ m ih =>
      unfold bitLen at ih ⊢
      rw [pow_succ, Int.natAbs_mul]
      have hsz : Nat.size ((lam ^ m).natAbs * lam.natAbs) ≤ Nat.size (lam ^ m).natAbs + Nat.size lam.natAbs := by
        rw [Nat.size_le]
        have h1 : (lam ^ m).natAbs < 2 ^ Nat.size (lam ^ m).natAbs := Nat.lt_size_self _
        have h2 : lam.natAbs < 2 ^ Nat.size lam.natAbs := Nat.lt_size_self _
        calc (lam ^ m).natAbs * lam.natAbs
            < 2 ^ Nat.size (lam ^ m).natAbs * 2 ^ Nat.size lam.natAbs :=
              Nat.mul_lt_mul_of_lt_of_lt h1 h2
          _ = 2 ^ (Nat.size (lam ^ m).natAbs + Nat.size lam.natAbs) := (pow_add 2 _ _).symm
      rw [Int.natAbs_pow] at ih hsz ⊢
      have : (m + 1) * (Nat.size lam.natAbs + 1 + 1) + 2 =
          m * (Nat.size lam.natAbs + 1 + 1) + 2 + Nat.size lam.natAbs + 2 := by ring
      omega
  have hsumB : (SExpr.sumE ((List.finRange b).map fun k =>
      SExpr.mul (.const (lam ^ (k.1 + 1))) (sigSExpr p c b hp φ_inv d₁ (fun j => T j k)))).meas ≤
      b * ((b + 1) * (bitLen lam + 2) + (c ^ 3 * (bitLen d₁ + 8) + 4) + 8) + 4 := by
    refine (SExpr.meas_sumE_le _ ((b + 1) * (bitLen lam + 2) + (c ^ 3 * (bitLen d₁ + 8) + 4) + 6) fun e he => ?_).trans ?_
    · obtain ⟨k, _, rfl⟩ := List.mem_map.1 he
      have hm := SExpr.meas_mul_le (.const (lam ^ (k.1 + 1)) : SExpr n) (sigSExpr p c b hp φ_inv d₁ (fun j => T j k))
      rw [SExpr.meas_const] at hm
      have hb1 := hbitPow (k.1 + 1)
      have hkl : k.1 + 1 ≤ b + 1 := by have := k.isLt; omega
      have hmul : (k.1 + 1) * (bitLen lam + 1) ≤ (b + 1) * (bitLen lam + 2) :=
        Nat.mul_le_mul hkl (by omega)
      have hs := hsig (fun j => T j k)
      omega
    · rw [List.length_map, List.length_finRange]
  dsimp only
  omega

end OuterSLPProofs

end GaloisGroups.E2E.Primitive.PhaseC_HA
