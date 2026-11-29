import Mathlib
import GaloisGroups.E2E.Interface.Labels

/-!
# Concrete data, sizes and interpretation maps (plan §2.2)

Oracle queries and answers are concrete data with a bit size, and each kind of data has an
interpretation in Mathlib objects; the oracle specifications (`Oracles.lean`) are stated through
these interpretations, and the cost bounds through the sizes.

* `bitLen z`, `ratSize q`, `polySize f` (the bit size `s` of `f ∈ ℤ[X]`), `qpolySize`.
* Complex approximations: `ℚ × ℚ`, read as `toC a = a.1 + a.2 i`.
* `listToPoly c = Σ c_i X^i`.
* Number fields: `NFData` (a monic defining polynomial `μ ∈ ℤ[X]`, an approximation and a radius
  singling out one complex root `θ`); `NFData.Valid`, `NFData.gen` (= `θ`), `NFData.field`
  (= `ℚ(θ) ⊆ ℂ`), `NFData.size`; `NFData.rat` (the presentation of `ℚ`).
* Elements and polynomials over a number field: coefficient vectors `List ℚ` in the power basis of
  `θ`, `eltVal`, `eltVal_mem`; `NFPoly = List (List ℚ)`, `NFPoly.toC : ℂ[X]`,
  `NFPoly.toK : K.field[X]` and `NFPoly.map_toK`.
* Graphs on `Fin N` by Boolean adjacency (`GraphData`, `GraphData.toGraph`).
* Permutations: `Equiv.Perm (Fin n)`, size `permSize n`; groups are given by lists of generators.
-/

namespace GaloisGroups.E2E

open Polynomial

noncomputable section

/-! ### Integers, rationals, polynomials -/

/-- Bit length of an integer, with one bit for the sign. -/
def bitLen (z : ℤ) : ℕ := Nat.size z.natAbs + 1

/-- Bit size of a rational number. -/
def ratSize (q : ℚ) : ℕ := bitLen q.num + bitLen q.den

/-- Bit size of `f ∈ ℤ[X]`: the sum of the bit lengths of its coefficients. This is the size `s` of
the paper's input. -/
def polySize (f : ℤ[X]) : ℕ := ∑ i ∈ Finset.range (f.natDegree + 1), bitLen (f.coeff i)

/-- Bit size of `f ∈ ℚ[X]`. -/
def qpolySize (f : ℚ[X]) : ℕ := ∑ i ∈ Finset.range (f.natDegree + 1), ratSize (f.coeff i)

/-- A complex approximation `a.1 + a.2 i`. -/
def toC (a : ℚ × ℚ) : ℂ := ⟨a.1, a.2⟩

/-- Size of a complex approximation. -/
def approxSize (a : ℚ × ℚ) : ℕ := ratSize a.1 + ratSize a.2

/-- The polynomial `Σ c_i X^i` with coefficient list `c`. -/
def listToPoly : List ℚ → ℚ[X]
  | [] => 0
  | a :: c => C a + X * listToPoly c

/-- Size of a coefficient vector. -/
def listSize (c : List ℚ) : ℕ := (c.map ratSize).sum + 1

/-! ### Number fields -/

/-- A number field inside `ℂ`, given by a monic defining polynomial `μ` of a primitive element `θ`
and an approximation `approx` with `|θ - approx| < 2^{-radius}` singling out the root `θ`. -/
structure NFData where
  μ : ℤ[X]
  approx : ℚ × ℚ
  radius : ℕ

namespace NFData

variable (K : NFData)

/-- The complex roots of `μ` within `2^{-radius}` of the approximation. -/
def nearRoots : Set ℂ :=
  {θ | θ ∈ (fQ K.μ).rootSet ℂ ∧ ‖θ - toC K.approx‖ < (2 : ℝ) ^ (-(K.radius : ℤ))}

/-- A valid presentation: `μ` is monic irreducible and exactly one root is near the approximation. -/
def Valid : Prop :=
  K.μ.Monic ∧ Irreducible K.μ ∧ ∃! θ, θ ∈ K.nearRoots

open Classical in
/-- The primitive element `θ` (the root near the approximation; `0` for invalid data). -/
def gen : ℂ := if h : ∃ θ, θ ∈ K.nearRoots then h.choose else 0

theorem gen_mem_nearRoots (h : K.Valid) : K.gen ∈ K.nearRoots := by
  have hex : ∃ θ, θ ∈ K.nearRoots := h.2.2.exists
  unfold gen
  split
  · next h' => exact h'.choose_spec
  · next h' => exact absurd hex h'

theorem gen_isRoot (h : K.Valid) : K.gen ∈ (fQ K.μ).rootSet ℂ := (K.gen_mem_nearRoots h).1

/-- The number field `ℚ(θ) ⊆ ℂ`. -/
def field : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {K.gen}

/-- Size of the presentation. -/
def size : ℕ := polySize K.μ + approxSize K.approx + K.radius

/-- The presentation of `ℚ`: `μ = X`, `θ = 0`. -/
def rat : NFData := ⟨X, (0, 0), 0⟩

end NFData

/-- The element `Σ c_i θ^i` of `K` given by the coefficient vector `c`. -/
def eltVal (K : NFData) (c : List ℚ) : ℂ := aeval K.gen (listToPoly c)

theorem eltVal_mem (K : NFData) (c : List ℚ) : eltVal K c ∈ K.field := by
  have h := Polynomial.aeval_mem_adjoin_singleton ℚ K.gen (p := listToPoly c)
  exact IntermediateField.algebra_adjoin_le_adjoin ℚ {K.gen} h

/-- A polynomial over a number field, by the coefficient vectors of its coefficients
(constant term first). -/
abbrev NFPoly : Type := List (List ℚ)

/-- The polynomial over `ℂ`. -/
def NFPoly.toC (K : NFData) : NFPoly → ℂ[X]
  | [] => 0
  | c :: g => C (eltVal K c) + X * NFPoly.toC K g

/-- The polynomial over the number field `K`. -/
def NFPoly.toK (K : NFData) : NFPoly → K.field[X]
  | [] => 0
  | c :: g => C ⟨eltVal K c, eltVal_mem K c⟩ + X * NFPoly.toK K g

theorem NFPoly.map_toK (K : NFData) (g : NFPoly) :
    (g.toK K).map (algebraMap K.field ℂ) = g.toC K := by
  induction g with
  | nil => simp [NFPoly.toK, NFPoly.toC]
  | cons c g ih =>
    simp only [NFPoly.toK, NFPoly.toC, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul,
      Polynomial.map_X, ih]
    rfl

/-- Size of a polynomial over a number field. -/
def NFPoly.size (g : NFPoly) : ℕ := (g.map listSize).sum + 1

/-! ### Graphs and permutations -/

/-- A graph on `Fin N` given by a Boolean adjacency matrix (read symmetrically, loops ignored). -/
structure GraphData where
  N : ℕ
  adj : Fin N → Fin N → Bool

/-- The simple graph of `Γ`: `i ~ j` iff `i ≠ j` and `adj i j` or `adj j i`. -/
def GraphData.toGraph (Γ : GraphData) : SimpleGraph (Fin Γ.N) where
  Adj i j := i ≠ j ∧ (Γ.adj i j = true ∨ Γ.adj j i = true)
  symm := ⟨fun _ _ ⟨h, h'⟩ => ⟨Ne.symm h, h'.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- Size of a graph. -/
def GraphData.size (Γ : GraphData) : ℕ := Γ.N * Γ.N + 1

/-- Size of a permutation of `Fin n` (its table). -/
def permSize (n : ℕ) : ℕ := n * (Nat.size n + 1)

/-- Size of a list of permutations of `Fin n`. -/
def permListSize (n : ℕ) (l : List (Equiv.Perm (Fin n))) : ℕ := l.length * permSize n + 1

/-! ### Roots over `ℂ` of polynomials over subfields -/

instance fact_splits_complex' {F : Type*} [Field F] [Algebra F ℂ] (p : F[X]) :
    Fact ((p.map (algebraMap F ℂ)).Splits) :=
  ⟨IsAlgClosed.splits _⟩

end

end GaloisGroups.E2E
