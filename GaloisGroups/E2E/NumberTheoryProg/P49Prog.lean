import GaloisGroups.E2E.NumberTheoryProg.P12Search
import GaloisGroups.E2E.Geometry.CompPerm
import GaloisGroups.E2E.Core.CostLib
import GaloisGroups.E2E.Interface.Statements2

/-!
# The program of Proposition 4.9 (the outer part of Theorem A4)

`outerProg model coord c f a` computes `G` between `S` and `A` from readings modulo primes
(D.22–D.25). The geometric steps (recognition of the family, the model data `S`, `ψ`, `e`, and the
coordinatization of residue roots, Lemma 4.7 and Proposition 4.8) are the subroutines `model` and
`coord` of WP-6; their contract is `OuterSubsSpec` (`P49Spec.lean`).

1. **Model** (Proposition 4.8). `M ← model f a`: generators of `S` in coordinates, the order `e` of
   the field-automorphism group `C_e` and the field part `ψ : A → ℤ/e`.
2. **Scan** (D.24). For every prime `p ≤ B = c (2n + s + 2)^c` with `p ∤ disc f` (`sepModB`):
   * **residue roots**: the least `κ ≤ n²` with `m ← finiteField p κ` and `R ← ffRoots p m f` of
     length `n` (`resRoots`); `R` are the roots of `f` in `𝔽_p[x]/(m)`;
   * **coordinates**: `ι_p ← coord f a M p m R` (Lemma 4.7 on the residue roots);
   * **reading** (D.22): `F_p = ι_p φ_p ι_p⁻¹`, `φ_p` the permutation `R_i ↦ R_i^p` (`frobPerm`).
3. **Twist** (D.25). The first reading `r₀` (prime `p₀`) whose field part `ψ(F_{p₀})` generates all
   `ψ(F_p)`; the output generators are `S`, the readings with `ψ(F_p) = 0`, and `F_{p₀}`, transported
   to the residue roots at `p₀` by `ι_{p₀}`; the residue labels are `R` at `p₀`.

Charged: `B + 1` steps for the scan, `model`, at most `n²` pairs of `finiteField`/`ffRoots`
queries and one call of `coord` per scanned prime.

Uncharged local steps:
* for each `p ≤ B`: the primality test by `minFac` and the Euclidean algorithm modulo `p` on `f, f'`;
* for each scanned prime: `n` powers `R_i^p` in `𝔽_p[x]/(m)` (`p` multiplications and reductions of
  polynomials of degree `< κ ≤ n²`), `n²` equality tests modulo `(p, m)`, the inverse search of
  `permOfFun` (`n²` comparisons), two products of permutations;
* the evaluations of `M.psi` (one per reading) and the generation test (`e ≤ n` multiples per pair
  of readings);
* the conjugation of at most `|S-gens| + B + 1` generators by `ι_{p₀}`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ### Arithmetic in `𝔽_p[x]/(m)` on coefficient lists (constant term first) -/

/-- The modulus `m mod p`, leading coefficient first, normalized. -/
def modBE (p : ℕ) (m : ℤ[X]) : List ℤ := normBE p (coeffs m).reverse

/-- The remainder of `l` modulo `mB` over `𝔽_p`, constant term first. -/
def remLE (p : ℕ) (mB l : List ℤ) : List ℤ := (remBE p mB l.length (normBE p l.reverse)).reverse

/-- The product in `𝔽_p[x]/(m)`. -/
def mulMod (p : ℕ) (mB a b : List ℤ) : List ℤ := remLE p mB (pmul a b)

/-- The power `a^k` in `𝔽_p[x]/(m)`. -/
def powMod (p : ℕ) (mB a : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => mulMod p mB (powMod p mB a k) a

/-- `a ≡ b` in `𝔽_p[x]/(m)`. -/
def eqMod (p : ℕ) (mB a b : List ℤ) : Bool := (remLE p mB (psub a b)).all fun z => z % (p : ℤ) == 0

/-! ### The Frobenius permutation of the residue roots -/

/-- `i ↦ j` with `R_j = R_i^p` (`i` itself if there is none). -/
def frobFun {n : ℕ} (p : ℕ) (mB : List ℤ) (R : List (List ℤ)) (i : Fin n) : Fin n :=
  ((List.finRange n).find? fun j : Fin n =>
    eqMod p mB (R.getD j.1 []) (powMod p mB (R.getD i.1 []) p)).getD i

/-- The permutation `R_i ↦ R_i^p` of the residue roots. -/
def frobPerm {n : ℕ} (p : ℕ) (m : ℤ[X]) (R : List ℤ[X]) : Perm (Fin n) :=
  Geometry.permOfFun (frobFun p (modBE p m) (R.map coeffs))

/-! ### Residue roots -/

/-- One step of the search for `κ`: keep a result, otherwise try `κ + 1`. -/
def resStep (f : ℤ[X]) (p : ℕ) (acc : Option (ℤ[X] × List ℤ[X])) (κ : ℕ) :
    GProg (Option (ℤ[X] × List ℤ[X])) :=
  match acc with
  | some r => pure (some r)
  | none => do
    let m ← ask (.finiteField p (κ + 1))
    let R ← ask (.ffRoots p m f)
    pure (if (R : List ℤ[X]).length = f.natDegree then some (m, R) else none)

/-- The roots of `f` in `𝔽_p[x]/(m)` for the least `κ ≤ n²` where `f` splits. -/
def resRoots (f : ℤ[X]) (p : ℕ) : GProg (Option (ℤ[X] × List ℤ[X])) :=
  (List.range (f.natDegree ^ 2)).foldlM (resStep f p) none

/-! ### The subroutines of WP-6 -/

/-- The model data of Proposition 4.8: generators of `S` in coordinates, the order `e` of the
group of field automorphisms, and the field part `ψ : A → ℤ/e`. -/
structure OuterModel (n : ℕ) where
  sGens : List (Perm (Fin n))
  e : ℕ
  psi : Perm (Fin n) → ZMod e

/-- Programs computing the model data. -/
abbrev ModelProg : Type := (f : ℤ[X]) → List (ℚ × ℚ) → GProg (Option (OuterModel f.natDegree))

/-- Programs coordinatizing residue roots `R ⊆ 𝔽_p[x]/(m)`: the coordinate of each root. -/
abbrev CoordProg : Type := (f : ℤ[X]) → List (ℚ × ℚ) → OuterModel f.natDegree → ℕ → ℤ[X] →
  List ℤ[X] → GProg (Option (Perm (Fin f.natDegree)))

/-! ### Readings -/

/-- A reading at `p`: the residue roots `R` in `𝔽_p[x]/(m)`, their coordinatization `ι` and
`F = ι φ_p ι⁻¹`. -/
structure Reading (n : ℕ) where
  p : ℕ
  m : ℤ[X]
  R : List ℤ[X]
  ι : Perm (Fin n)
  F : Perm (Fin n)

/-- The reading at `p`. -/
def readingP (coord : CoordProg) (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : OuterModel f.natDegree)
    (p : ℕ) : GProg (Option (Reading f.natDegree)) := do
  let res ← resRoots f p
  match res with
  | none => pure none
  | some (m, R) => do
    let ιo ← coord f a M p m R
    match ιo with
    | none => pure none
    | some ι => pure (some ⟨p, m, R, ι, ι * frobPerm p m R * ι⁻¹⟩)

/-- The primes of the scan: `p ≤ B`, `p` prime, `f mod p` separable. -/
def scanPrimes (f : ℤ[X]) (B : ℕ) : List ℕ :=
  (List.range (B + 1)).filter fun p => isPrimeB p && sepModB (coeffs f) p

/-- `ψ(F)` generates a subgroup of `ℤ/e` containing `ψ(F')`. -/
def genTest {n : ℕ} (M : OuterModel n) (F F' : Perm (Fin n)) : Bool :=
  (List.range M.e).any fun j => decide ((j : ZMod M.e) * M.psi F = M.psi F')

/-- The bound of the scan, `c (2n + s + 2)^c`. -/
def bound49 (c : ℕ) (f : ℤ[X]) : ℕ := c * (2 * f.natDegree + polySize f + 2) ^ c

/-- The output from the readings `rs`, the model `M` and the chosen reading `r₀`. -/
def outerOut {n : ℕ} (M : OuterModel n) (rs : List (Reading n)) (r₀ : Reading n) : OuterOut n :=
  ⟨((M.sGens ++ ((rs.filter fun r => decide (M.psi r.F = 0)).map Reading.F) ++ [r₀.F]).map
      fun g => r₀.ι⁻¹ * g * r₀.ι), r₀.p, r₀.m, r₀.R⟩

/-- **The program of Proposition 4.9** (see the module docstring for the steps, the charged
queries and the uncharged local steps). -/
def outerProg (model : ModelProg) (coord : CoordProg) (c : ℕ) : OuterProg := fun f a => do
  stepsP (bound49 c f + 1)
  let Mo ← model f a
  match Mo with
  | none => pure none
  | some M => do
    let rds ← (scanPrimes f (bound49 c f)).mapM (readingP coord f a M)
    let rs := rds.filterMap id
    match rs.find? (fun r => rs.all fun r' => genTest M r.F r'.F) with
    | none => pure none
    | some r₀ => pure (some (outerOut M rs r₀))

end GaloisGroups.E2E.NumberTheoryProg
