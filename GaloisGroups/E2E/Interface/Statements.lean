import Mathlib
import GaloisGroups.E2E.Interface.Contracts

/-!
# The final statements of the paper (plan §3.3, `Statements`)

The theorems that WP-9 proves from `Literature`, `AnalyticLiterature`, `Level0Spec` and the
contracts. The input `f ∈ ℤ[X]` is irreducible of positive degree (not necessarily monic; the
reduction to monic `f` is B.1). An algorithm outputs root approximations, which fix the labels
(`LabelledBy`), and generators of `G` on these labels.

* `TheoremA`, `Theorem11` (with the same program), `TheoremA3`, `TheoremA4`.
* `Prop12 = Prop12Spec`, `Prop13 = Prop13Spec`, `Theorem64 = ShaCycSpec`.
* `TheoremB` (part (a) and the program of part (b)), `TheoremC2`.

The statement of Theorem 6.2 is written with the tower model of the towers package and is added
when that model is fixed (coordination item in the WP-0 report).
-/

namespace GaloisGroups.E2E

open Polynomial Equiv

noncomputable section

/-- Admissible input: irreducible of positive degree. -/
def InputOK (f : ℤ[X]) : Prop := Irreducible f ∧ 0 < f.natDegree

/-- Output of the algorithm of Theorem A. -/
structure AOut (n : ℕ) where
  approx : List (ℚ × ℚ)
  primitive : Bool
  gens : List (Perm (Fin n))
  order : ℕ

/-- Correctness and the running time `n^{O(log n)} poly(s)` of a program for Theorem A. -/
def IsTheoremAAlg (prog : (f : ℤ[X]) → GProg (AOut f.natDegree)) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (Literature → AutAlternating → ∀ f, InputOK f →
      (((prog f).run O).primitive = true ↔ IsPrimitiveGal f) ∧
      (IsPrimitiveGal f → ∃ ℓ : Labelling f, LabelledBy (fQ f) ((prog f).run O).approx ℓ ∧
        genGroup ((prog f).run O).gens = GalLab f ℓ ∧
        ((prog f).run O).order = Nat.card (GalLab f ℓ))) ∧
    ∃ K : ℕ, ∀ f, (prog f).cost O ≤ K * (polySize f + 2) ^ (K * (Nat.log 2 f.natDegree + 1))

/-- **Theorem A.** There is an algorithm that decides whether `G` is primitive and, if it is,
computes `G` on complex labels and `|G|` in time `n^{O(log n)} poly(s)`. -/
def TheoremA : Prop := ∃ prog, IsTheoremAAlg prog

/-- The running times of Theorem 1.1 for a program of Theorem A: `poly(n, s)` if `A_n ≤ G` or `G`
is 3-transitive, `poly(n, s, 2^r r!)` for Cameron groups of type `(m, k, r)` with `m ≥ 5`. -/
def IsTheorem11Alg (prog : (f : ℤ[X]) → GProg (AOut f.natDegree)) : Prop :=
  ∀ O : GOracle, Level0Spec O → Literature → AutAlternating →
    ∃ K : ℕ, ∀ f, InputOK f → ∀ ℓ : Labelling f,
      (IsGiant (GalLab f ℓ) → (prog f).cost O ≤ K * (polySize f + 2) ^ K) ∧
      (IsKTransitiveGal f 3 → (prog f).cost O ≤ K * (polySize f + 2) ^ K) ∧
      ∀ m k r, IsCameron (GalLab f ℓ) m k r → 5 ≤ m →
        (prog f).cost O ≤ K * (polySize f + 2 ^ r * r.factorial + 2) ^ K

/-- **Theorem 1.1.** The algorithm of Theorem A has these running times; for Cameron groups with
`m ≥ 5`, `5^r ≤ n`. -/
def Theorem11 : Prop :=
  (∃ prog, IsTheoremAAlg prog ∧ IsTheorem11Alg prog) ∧
    ∀ (Ω : Type) [Fintype Ω] (G : Subgroup (Perm Ω)) (m k r : ℕ), IsCameron G m k r → 5 ≤ m →
      5 ^ r ≤ Fintype.card Ω

/-- **Theorem A3.** A `poly(n, s)` algorithm that decides whether `G` is 3-transitive and, if it
is, computes `G` on complex labels. -/
def TheoremA3 : Prop :=
  ∃ prog : (f : ℤ[X]) → GProg (List (ℚ × ℚ) × Option (List (Perm (Fin f.natDegree)))),
    ∀ O : GOracle, Level0Spec O →
      (Literature → ∀ f, InputOK f →
        (((prog f).run O).2.isSome ↔ IsKTransitiveGal f 3) ∧
        ∀ gens, ((prog f).run O).2 = some gens →
          ∃ ℓ : Labelling f, LabelledBy (fQ f) ((prog f).run O).1 ℓ ∧ genGroup gens = GalLab f ℓ) ∧
      ∃ K : ℕ, ∀ f, (prog f).cost O ≤ K * (polySize f + 2) ^ K

/-- Output of the algorithm of Theorem A4: complex approximations, the 2-transitivity flag,
generators, and optional residue labels (`p_0`, `m`, labels in `𝔽_{p_0}[x]/(m)`). -/
structure A4Out (n : ℕ) where
  approx : List (ℚ × ℚ)
  twoTransitive : Bool
  gens : List (Perm (Fin n))
  residue : Option (OuterOut n)

/-- **Theorem A4.** Assume QRH. A `poly(n, s)` algorithm decides whether `G` is 2-transitive and,
if it is, computes `G` on labelled roots: on residue labels for an explicit prime `p_0` of polynomial
size in the cases of Proposition 4.9, on complex labels otherwise. The input is monic: residue labels
are images of the roots in `ℤ[α_1, …, α_n]` (`rootRing f`), which needs integral roots; a
non-monic `f` is first replaced by `a_n^{n-1} f(x/a_n)` (B.1). -/
def TheoremA4 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → QRH δ →
    ∃ prog : (f : ℤ[X]) → GProg (A4Out f.natDegree),
      ∀ O : GOracle, Level0Spec O →
        (Literature → AnalyticLiterature → ∀ f, InputOK f → f.Monic →
          (((prog f).run O).twoTransitive = true ↔ IsKTransitiveGal f 2) ∧
          (IsKTransitiveGal f 2 →
            (((prog f).run O).residue = none → ∃ ℓ : Labelling f,
              LabelledBy (fQ f) ((prog f).run O).approx ℓ ∧
              genGroup ((prog f).run O).gens = GalLab f ℓ) ∧
            ∀ out, ((prog f).run O).residue = some out →
              out.gens = ((prog f).run O).gens ∧ (∃ ℓ : Labelling f, out.LabelsOK ℓ) ∧
              ∀ ℓ : Labelling f, out.LabelsOK ℓ → genGroup out.gens = GalLab f ℓ)) ∧
        ∃ K : ℕ, ∀ f, (prog f).cost O ≤ K * (polySize f + 2) ^ K ∧
          ∀ out, ((prog f).run O).residue = some out → out.p₀ ≤ K * (polySize f + 2) ^ K

/-- **Proposition 1.2.** -/
def Prop12 : Prop := Prop12Spec

/-- **Proposition 1.3.** -/
def Prop13 : Prop := Prop13Spec

/-- **Theorem 6.4.** -/
def Theorem64 : Prop := ShaCycSpec

/-- **Theorem B**, part (a): with `f` the minimal polynomial of a square root of `δ`, the relation
module is one of the four modules, and `|Gal(f)| = |P| 2^{m - dim R}`, i.e.
`|Gal(f)| |R| = |P| 2^m`; part (b) is the program of `ThmBSpec`. -/
def TheoremB : Prop :=
  (∀ (g : ℤ[X]) (ℓ : Labelling g) (d : ℚ[X]) (hm : 3 ≤ g.natDegree),
    g.Monic → Irreducible g → alternatingGroup _ ≤ GalLab g ℓ →
    let δ := aeval (ℓ ⟨0, by omega⟩ : ℂ) d
    δ ≠ 0 → (¬ ∃ y ∈ IntermediateField.adjoin ℚ {(ℓ ⟨0, by omega⟩ : ℂ)}, y ^ 2 = δ) →
    δ ∉ Set.range (algebraMap ℚ ℂ) →
    (relModule ℓ d = {0} ∨ relModule ℓ d = {0, 1} ∨ relModule ℓ d = {v | ∑ i, v i = 0} ∨
        relModule ℓ d = Set.univ) ∧
      ∀ s : ℂ, s ^ 2 = δ →
        Nat.card (minpoly ℚ s).Gal * Nat.card (relModule ℓ d) =
          Nat.card (GalLab g ℓ) * 2 ^ g.natDegree) ∧
  ThmBSpec

/-- A certificate for Theorem C2: a prime `q ∤ disc f` with `2 ≤ #{x ∈ 𝔽_q : f(x) = 0} ≤ p - 1`. -/
def IsC2Certificate (f : ℤ[X]) (q : ℕ) [Fact q.Prime] : Prop :=
  ¬ (q : ℤ) ∣ f.discr ∧ 2 ≤ rootCountMod f q ∧ rootCountMod f q ≤ f.natDegree - 1

/-- **Theorem C2.** For `f` of prime degree `p`: (1) a certificate proves that `G` is not solvable;
(2) for `p ∉ {11, 23}` not of the form `(ℓ^d - 1)/(ℓ - 1)`, a certificate proves `A_p ≤ G` (under
[JZ23]); (3) under QRH a certificate exists below `(δ^{-1} p log|disc f|)^{C/δ}`, with `C` chosen
after `δ` (`C2SpecQRH`; the constant of [FSW26] (a) in `FSWChebotarev δ` may depend on `δ`). -/
def TheoremC2 : Prop :=
  (∀ (f : ℤ[X]) (ℓ : Labelling f) (q : ℕ) [Fact q.Prime], f.Monic → Irreducible f →
    f.natDegree.Prime → IsC2Certificate f q → ¬ Group.IsSolvable (GalLab f ℓ)) ∧
  (JZ23PrimeDegree → ∀ (f : ℤ[X]) (ℓ : Labelling f) (q : ℕ) [Fact q.Prime], f.Monic →
    Irreducible f → f.natDegree.Prime → f.natDegree ≠ 11 → f.natDegree ≠ 23 →
    (∀ l d : ℕ, IsPrimePow l → 2 ≤ d → f.natDegree * (l - 1) ≠ l ^ d - 1) →
    IsC2Certificate f q → IsGiant (GalLab f ℓ)) ∧
  C2SpecQRH

end

end GaloisGroups.E2E
