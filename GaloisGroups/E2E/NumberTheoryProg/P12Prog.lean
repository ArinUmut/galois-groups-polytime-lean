import GaloisGroups.E2E.NumberTheoryProg.P12Numerics
import GaloisGroups.E2E.NumberTheoryProg.P12Data
import GaloisGroups.E2E.Core.ContractsWP1
import GaloisGroups.E2E.CameronGalois.SLPBuild
import GaloisGroups.E2E.Interface.Statements2

/-!
# The program of Proposition 1.2

`red12 c primAlg h a` computes the Galois group of `h` on the labels of `a` from a polynomial-time
algorithm `primAlg` for primitive Galois groups:

1. **Primes** (E.3). The first three primes `ℓ₁ < ℓ₂ < ℓ₃ ≤ B = c (k + s + 2)^c` with `ℓ ≥ 7`,
   `ℓ ∤ disc h` and a root `r_j` of `h mod ℓ_j` (`primeList`).
2. **The quintic** (E.4). `q₂ ← finiteField ℓ₂ 5`, `u ← finiteField ℓ₃ 2` [Sho90]; `A`, `y` by CRT
   (`quinticA`, `quinticY`); `g = A(X) + yγX`.
3. **The norm polynomial** `N = ∏_i (A + y r_i X) ∈ ℤ[X]` (`normPoly`), and its roots to
   `coordPrec` bits (`approxRoots`, [Pan02]).
4. **Coordinates.** For each approximation `x`, the label `i` of `h` matched by
   `Γ(x) = -A(x)/(yx)` (`coordPt`, `Core.matchLabelP`); the roots of `g_i` are the five labels with
   coordinate `i`, in increasing order (`coordGroups`).
5. **The polynomial `f`** (E.6). For `c' = 1, 2, …, cMax k`: the labelled resolvent of
   `Φ_{c'}(w) = Σ_i Σ_{j=1}^{2k} c'^j ξ_{i,w_i}^j`, `w ∈ [5]^k` (`Core.labResP`, expressions `phiSLP`),
   until the values are distinct; it returns `f ∈ ℤ[X]` and approximations labelling its roots by
   `w` (`findRes`).
6. **Read-off** (E.10). `gens ← primAlg f b`; the output is `readoff` of each generator.

Charged: `B + 1` steps for the scan, two `finiteField` queries, one `approxRoots` query, `5k` calls
of `matchLabelP`, at most `cMax k` calls of `labResP`, one call of `primAlg`.

Uncharged local steps:
* for each `ℓ ≤ B`: primality by `minFac`, the Euclidean algorithm on `h, h'` modulo `ℓ`
  (`euclidOps_le`), the scan of `r < ℓ` with Horner's rule;
* eleven `crt` runs on three primes and three Fermat inverses (`crtOps_le`);
* `normPoly` (`normPolyOps_le`) and `intPoly`;
* `5k` evaluations of `Γ` in `ℚ(i)` (Horner of degree 5, one complex division), the clamp and the
  rounding;
* the grouping `coordGroups` (`k` filters of a list of length `5k`) and the check of the group sizes;
* building the `5^k` expressions `phiSLP` (each `O(k^3)` nodes) per tried `c'`;
* `readoff` of each generator (`O(k^2)` digit comparisons).
-/

open Polynomial

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.Core Equiv

/-! ### The expressions `Φ_c` -/

/-- `Φ_c(w) = Σ_i Σ_{j=1}^{d} c^j X_{v i}^j` as an expression tree. -/
def phiE {M k : ℕ} (v : Fin k → Fin M) (d c : ℕ) : SExpr M :=
  SExpr.sumE ((List.finRange k).map fun i =>
    SExpr.sumE ((List.range d).map fun j =>
      SExpr.mul (SExpr.powE (SExpr.const (c : ℤ)) (j + 1)) (SExpr.powE (SExpr.var (v i)) (j + 1))))

theorem sum_Icc_eq_sum_range {M : Type*} [AddCommMonoid M] (g : ℕ → M) (d : ℕ) :
    ∑ j ∈ Finset.Icc 1 d, g j = ∑ j ∈ Finset.range d, g (j + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem list_range_sum {M : Type*} [AddCommMonoid M] (g : ℕ → M) (d : ℕ) :
    ((List.range d).map g).sum = ∑ j ∈ Finset.range d, g j := by
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe,
    Multiset.sum_coe]

theorem eval_phiE {R : Type*} [CommRing R] {M k : ℕ} (v : Fin k → Fin M) (d c : ℕ)
    (x : Fin M → R) :
    (phiE v d c).eval x = ∑ i, ∑ j ∈ Finset.Icc 1 d, (c : R) ^ j * (x (v i)) ^ j := by
  simp only [phiE, SExpr.eval_sumE, List.map_map]
  rw [Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, SExpr.eval_sumE, List.map_map]
  rw [sum_Icc_eq_sum_range, ← list_range_sum]
  congr 1
  apply List.map_congr_left
  intro j _
  simp [SExpr.eval, SExpr.eval_powE]

/-! ### The program -/

/-- The bound of the prime search, `c (k + s + 2)^c`. -/
def bound12 (c : ℕ) (h : ℤ[X]) : ℕ := c * (h.natDegree + polySize h + 2) ^ c

/-- The largest `c'` tried: `2k C(5^k, 2) + 1` (`Blocks.exists_Phi_injective`). -/
def cMax (k : ℕ) : ℕ := 2 * k * (5 ^ k).choose 2 + 1

/-- The labels with coordinate `i`, in increasing order. -/
def coordGroups (k : ℕ) (coords : List (Option (Fin k))) (i : Fin k) : List ℕ :=
  (List.range coords.length).filter fun t => coords.getD t none == some i

/-- The variable of the root `ξ_{i,j}`: the `j`-th label with coordinate `i`. -/
def varOf {M k : ℕ} (hM : 0 < M) (grp : Fin k → List ℕ) (i : Fin k) (j : Fin 5) : Fin M :=
  ⟨(grp i).getD j 0 % M, Nat.mod_lt _ hM⟩

/-- The straight-line program of `Φ_c(w)` for the label `m` of `w`. -/
def phiSLP {M k : ℕ} (hM : 0 < M) (grp : Fin k → List ℕ) (d c : ℕ) (m : Fin (5 ^ k)) : SLP M :=
  (phiE (fun i => varOf hM grp i (decode (rfl : 5 ^ k = 5 ^ k) m i)) d c).toSLP

/-- One step of the search for `c'`: keep a result, otherwise try the next `c'`. -/
def findStep (N : ℤ[X]) (b : List (ℚ × ℚ)) (k : ℕ) (E : ℕ → Fin (5 ^ k) → SLP N.natDegree)
    (acc : Option (ℤ[X] × List (ℚ × ℚ))) (c : ℕ) : GProg (Option (ℤ[X] × List (ℚ × ℚ))) :=
  match acc with
  | some r => pure (some r)
  | none => labResP N b (5 ^ k) (E (c + 1))

/-- The search for `c' ≤ cMax k` with distinct values `Φ_{c'}(w)`. -/
def findRes (N : ℤ[X]) (b : List (ℚ × ℚ)) (k : ℕ) (E : ℕ → Fin (5 ^ k) → SLP N.natDegree) :
    GProg (Option (ℤ[X] × List (ℚ × ℚ))) :=
  (List.range (cMax k)).foldlM (findStep N b k E) none

/-- The search for `f`, the call of `primAlg` and the read-off. -/
def red12Fin (primAlg : PrimProg) (h N : ℤ[X]) (b : List (ℚ × ℚ))
    (E : ℕ → Fin (5 ^ h.natDegree) → SLP N.natDegree) :
    GProg (List (Perm (Fin h.natDegree))) := do
  let res ← findRes N b h.natDegree E
  match res with
  | none => pure []
  | some (F, bf) => do
    let gens ← primAlg F bf
    pure (gens.map (readoff h.natDegree F.natDegree))

/-- The steps after the norm polynomial `N`: coordinates, `f`, `primAlg`, read-off. -/
def red12Core (primAlg : PrimProg) (h : ℤ[X]) (a : List (ℚ × ℚ)) (Al : List ℤ) (y : ℤ)
    (N : ℤ[X]) : GProg (List (Perm (Fin h.natDegree))) := do
  let b ← ask (.approxRoots N (coordPrec N h Al))
  let coords ← (b : List (ℚ × ℚ)).mapM fun z => matchLabelP h a (coordPt h Al y z)
  let grp := coordGroups h.natDegree coords
  if hok : 0 < N.natDegree ∧ (b : List (ℚ × ℚ)).length = N.natDegree ∧
      (∀ i, (grp i).length = 5) then
    red12Fin primAlg h N b fun c' => phiSLP hok.1 grp (2 * h.natDegree) c'
  else pure []

/-- The steps after the quintic: the norm polynomial and `red12Core`. -/
def red12Tail (primAlg : PrimProg) (h : ℤ[X]) (a : List (ℚ × ℚ)) (Al : List ℤ) (y : ℤ) :
    GProg (List (Perm (Fin h.natDegree))) :=
  red12Core primAlg h a Al y (intPoly (normPoly (coeffs h) Al y))

/-- **The program of Proposition 1.2** (see the module docstring for the steps, the charged
queries and the uncharged local steps). -/
def red12 (c : ℕ) (primAlg : PrimProg) : PrimProg := fun h a => do
  stepsP (bound12 c h + 1)
  if h.natDegree ≤ 1 then pure [] else
  match primeList (coeffs h) (bound12 c h) with
  | [(l₁, r₁), (l₂, _), (l₃, _)] => do
    let q2 ← ask (.finiteField l₂ 5)
    let u ← ask (.finiteField l₃ 2)
    red12Tail primAlg h a (quinticA l₁ l₂ l₃ r₁ q2 u) (quinticY l₁ l₂ l₃)
  | _ => pure []
end GaloisGroups.E2E.NumberTheoryProg
