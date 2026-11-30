import Mathlib
import GaloisGroups.E2E.Interface.Statements
import GaloisGroups.E2E.Interface.Contracts2

/-!
# The final statements about named programs (WP-0b)

`Statements.lean` states the algorithmic theorems as `∃ prog, …`. Here each of them is a predicate on
a program passed as a parameter, with the correctness clauses of `Statements.lean` under
`Level0Spec O` and the cost clauses under `Level0Spec O` and `AnsSizeBound O` (see
`E2E.Interface.Contracts2`). Under `SizeHyp` each predicate implies the corresponding statement of
`Statements.lean` (`theoremA_of`, …), which checks that the clauses are those of `Statements.lean`.

The end-to-end claim for an algorithmic theorem has three parts, all checked by Lean:

1. a named definition, e.g. `def algA : TheoremAProg := …`, assembled by WP-9 from the named
   programs of the packages, whose docstring lists its uncharged local steps;
2. `#assert_computable algA` in the audit file: `algA` is compiled code, so every value it returns
   is computed, and the only uncounted work is the listed local computation;
3. `theorem algA_correct : TheoremAFor algA` (correctness for every oracle meeting `Level0Spec`,
   and the cost bound when its answers also meet `AnsSizeBound`), with
   `#print axioms algA_correct` in the audit file.

Programs that need a constant of the literature (the cutoff of a prime search under QRH, the
constant `C` of Proposition 1.3) are families indexed by `ℕ`, and the statement asserts that some
index works; the family is one named definition.

Statements:

* `TheoremAFor algA`, `Theorem11Costs algA`, `Theorem11For algA`;
* `IsTheoremA3Alg`, `TheoremA4Clauses`, `IsTheoremA4Alg`;
* `PrimitiveAlgorithmSized`, `Prop12Clauses`, `IsProp12Alg` (a reduction `red : ℕ → PrimProg → PrimProg`),
  `IsProp13Alg` (families indexed by `C`);
* `TheoremBPartA`, `TheoremBFor`;
* `PaperAlgorithms` (the named programs of the paper) and `PaperAlgorithms.Correct`, with
  `PaperAlgorithms.statements` deriving the statements of `Statements.lean` under `SizeHyp`.

`Theorem64 = ShaCycSpec` and `TheoremC2` involve no program and carry over unchanged.
-/

namespace GaloisGroups.E2E

open Polynomial Equiv

noncomputable section

/-! ### Theorems A and 1.1 -/

/-- Programs for Theorem A. -/
abbrev TheoremAProg : Type := (f : ℤ[X]) → GProg (AOut f.natDegree)

/-- **Theorem A** for the program `algA`: the clauses of `IsTheoremAAlg`, with the cost under
`AnsSizeBound O`. -/
def TheoremAFor (algA : TheoremAProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (Literature → AutAlternating → ∀ f, InputOK f →
      (((algA f).run O).primitive = true ↔ IsPrimitiveGal f) ∧
      (IsPrimitiveGal f → ∃ ℓ : Labelling f, LabelledBy (fQ f) ((algA f).run O).approx ℓ ∧
        genGroup ((algA f).run O).gens = GalLab f ℓ ∧
        ((algA f).run O).order = Nat.card (GalLab f ℓ))) ∧
    (AnsSizeBound O →
      ∃ K : ℕ, ∀ f, (algA f).cost O ≤ K * (polySize f + 2) ^ (K * (Nat.log 2 f.natDegree + 1)))

theorem isTheoremAAlg_of {algA : TheoremAProg} (h : TheoremAFor algA) (hS : SizeHyp) :
    IsTheoremAAlg algA :=
  fun O hO => ⟨(h O hO).1, (h O hO).2 (hS O hO)⟩

theorem theoremA_of {algA : TheoremAProg} (h : TheoremAFor algA) (hS : SizeHyp) : TheoremA :=
  ⟨algA, isTheoremAAlg_of h hS⟩

/-- The running times of Theorem 1.1 for `algA` (the clauses of `IsTheorem11Alg`, under
`AnsSizeBound O`). -/
def Theorem11Costs (algA : TheoremAProg) : Prop :=
  ∀ O : GOracle, Level0Spec O → AnsSizeBound O → Literature → AutAlternating →
    ∃ K : ℕ, ∀ f, InputOK f → ∀ ℓ : Labelling f,
      (IsGiant (GalLab f ℓ) → (algA f).cost O ≤ K * (polySize f + 2) ^ K) ∧
      (IsKTransitiveGal f 3 → (algA f).cost O ≤ K * (polySize f + 2) ^ K) ∧
      ∀ m k r, IsCameron (GalLab f ℓ) m k r → 5 ≤ m →
        (algA f).cost O ≤ K * (polySize f + 2 ^ r * r.factorial + 2) ^ K

/-- **Theorem 1.1** for the program `algA` of Theorem A. -/
def Theorem11For (algA : TheoremAProg) : Prop :=
  (TheoremAFor algA ∧ Theorem11Costs algA) ∧
    ∀ (Ω : Type) [Fintype Ω] (G : Subgroup (Perm Ω)) (m k r : ℕ), IsCameron G m k r → 5 ≤ m →
      5 ^ r ≤ Fintype.card Ω

theorem theorem11_of {algA : TheoremAProg} (h : Theorem11For algA) (hS : SizeHyp) : Theorem11 :=
  ⟨⟨algA, isTheoremAAlg_of h.1.1 hS, fun O hO => h.1.2 O hO (hS O hO)⟩, h.2⟩

/-! ### Theorem A3 -/

/-- Programs for Theorem A3: approximations and, for 3-transitive `G`, generators. -/
abbrev TheoremA3Prog : Type :=
  (f : ℤ[X]) → GProg (List (ℚ × ℚ) × Option (List (Perm (Fin f.natDegree))))

/-- **Theorem A3** for the program `prog`. -/
def IsTheoremA3Alg (prog : TheoremA3Prog) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (Literature → ∀ f, InputOK f →
      (((prog f).run O).2.isSome ↔ IsKTransitiveGal f 3) ∧
      ∀ gens, ((prog f).run O).2 = some gens →
        ∃ ℓ : Labelling f, LabelledBy (fQ f) ((prog f).run O).1 ℓ ∧ genGroup gens = GalLab f ℓ) ∧
    (AnsSizeBound O → ∃ K : ℕ, ∀ f, (prog f).cost O ≤ K * (polySize f + 2) ^ K)

theorem theoremA3_of {prog : TheoremA3Prog} (h : IsTheoremA3Alg prog) (hS : SizeHyp) : TheoremA3 :=
  ⟨prog, fun O hO => ⟨(h O hO).1, (h O hO).2 (hS O hO)⟩⟩

/-! ### Theorem A4 -/

/-- Programs for Theorem A4. -/
abbrev TheoremA4Prog : Type := (f : ℤ[X]) → GProg (A4Out f.natDegree)

/-- The clauses of Theorem A4 for one program (monic input, see `TheoremA4`). -/
def TheoremA4Clauses (prog : TheoremA4Prog) : Prop :=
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
    (AnsSizeBound O → ∃ K : ℕ, ∀ f, (prog f).cost O ≤ K * (polySize f + 2) ^ K ∧
      ∀ out, ((prog f).run O).residue = some out → out.p₀ ≤ K * (polySize f + 2) ^ K)

/-- **Theorem A4** for the family `prog c`: under QRH, some cutoff `c` makes `prog c` meet the
clauses. -/
def IsTheoremA4Alg (prog : ℕ → TheoremA4Prog) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → QRH δ → ∃ c : ℕ, TheoremA4Clauses (prog c)

theorem theoremA4_of {prog : ℕ → TheoremA4Prog} (h : IsTheoremA4Alg prog) (hS : SizeHyp) :
    TheoremA4 := by
  intro δ hδ hδ' hQ
  obtain ⟨c, hc⟩ := h δ hδ hδ' hQ
  exact ⟨prog c, fun O hO => ⟨(hc O hO).1, (hc O hO).2 (hS O hO)⟩⟩

/-! ### Propositions 1.2 and 1.3 -/

/-- Programs that compute `G` on the labels of `a` (the type of `PrimitiveAlgorithm`). -/
abbrev PrimProg : Type := (f : ℤ[X]) → List (ℚ × ℚ) → GProg (List (Perm (Fin f.natDegree)))

/-- `PrimitiveAlgorithm` with the cost under `AnsSizeBound O`. -/
def PrimitiveAlgorithmSized (prog : PrimProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (∀ f a ℓ, GoodInput f a ℓ → IsPrimitiveGal f → genGroup ((prog f a).run O) = GalLab f ℓ) ∧
    (AnsSizeBound O → ∃ K : ℕ, ∀ f a, (prog f a).cost O ≤ K * (inSize f a + 2) ^ K)

theorem primitiveAlgorithmSized_of {prog : PrimProg} (h : PrimitiveAlgorithm prog) :
    PrimitiveAlgorithmSized prog :=
  fun O hO => ⟨(h O hO).1, fun _ => (h O hO).2⟩

/-- The clauses of Proposition 1.2 for the program `prog`. -/
def Prop12Clauses (prog : PrimProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (∀ h a ℓ, GoodInput h a ℓ → genGroup ((prog h a).run O) = GalLab h ℓ) ∧
    (AnsSizeBound O →
      ∃ K : ℕ, ∀ h a, (prog h a).cost O ≤ 2 ^ (K * (h.natDegree + 1)) * (inSize h a + 2) ^ K)

/-- **Proposition 1.2** for the reduction `red`: under QRH, for every polynomial-time algorithm
`primAlg` for primitive groups, some index `c` makes `red c primAlg` compute every Galois group in
time `2^{O(k)} poly(size)`. -/
def IsProp12Alg (red : ℕ → PrimProg → PrimProg) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → QRH δ → AnalyticLiterature → Literature →
    ∀ primAlg, PrimitiveAlgorithmSized primAlg → ∃ c : ℕ, Prop12Clauses (red c primAlg)

theorem prop12_of {red : ℕ → PrimProg → PrimProg} (h : IsProp12Alg red) (hS : SizeHyp) :
    Prop12 := by
  intro δ hδ hδ' hQ hA hL primAlg hp
  obtain ⟨c, hc⟩ := h δ hδ hδ' hQ hA hL primAlg (primitiveAlgorithmSized_of hp)
  exact ⟨red c primAlg, fun O hO => ⟨(hc O hO).1, (hc O hO).2 (hS O hO)⟩⟩

/-- Programs for Proposition 1.3 (indexed by the constant `C`). -/
abbrev Prop13Prog : Type :=
  ℕ → (h : ℤ[X]) → List (ℚ × ℚ) → GProg (Option (List (Perm (Fin h.natDegree))))

/-- **Proposition 1.3** for the families `prog C` and `check C`. -/
def IsProp13Alg (prog : Prop13Prog) (check : ℕ → ℤ[X] → GProg Bool) : Prop :=
  Literature → ∀ C : ℕ, 7 ≤ C →
    (∃ c : ℕ, ∀ (h : ℤ[X]) (ℓ : Labelling h), h.Monic → Irreducible h → Prop13Hyp C h →
      Nat.card (GalLab h ℓ) ≤ 2 ^ (c * (h.natDegree + 1))) ∧
    (∀ O : GOracle, Level0Spec O →
        (∀ h a ℓ, GoodInput h a ℓ → Prop13Hyp C h →
          ∃ gens, (prog C h a).run O = some gens ∧ genGroup gens = GalLab h ℓ) ∧
        (AnsSizeBound O →
          ∃ K : ℕ, ∀ h a, (prog C h a).cost O ≤ 2 ^ (K * (h.natDegree + 1)) * (inSize h a + 2) ^ K)) ∧
    (∀ O : GOracle, Level0Spec O →
        (SixTransitiveGiant → ∀ h : ℤ[X], h.Monic → Irreducible h →
          ((check C h).run O = true ↔
            ∀ α ∈ (fQ h).rootSet ℂ, ChainNoLargeGiant C (chainFields (ansChain O h) α))) ∧
        (AnsSizeBound O → ∃ K : ℕ, ∀ h, (check C h).cost O ≤ K * (polySize h + 2) ^ K))

theorem prop13_of {prog : Prop13Prog} {check : ℕ → ℤ[X] → GProg Bool}
    (h : IsProp13Alg prog check) (hS : SizeHyp) : Prop13 := by
  intro hL C hC
  obtain ⟨h1, h2, h3⟩ := h hL C hC
  exact ⟨h1, ⟨prog C, fun O hO => ⟨(h2 O hO).1, (h2 O hO).2 (hS O hO)⟩⟩,
    ⟨check C, fun O hO => ⟨(h3 O hO).1, (h3 O hO).2 (hS O hO)⟩⟩⟩

/-! ### Theorem B -/

/-- **Theorem B**, part (a). -/
def TheoremBPartA : Prop :=
  ∀ (g : ℤ[X]) (ℓ : Labelling g) (d : ℚ[X]) (hm : 3 ≤ g.natDegree),
    g.Monic → Irreducible g → alternatingGroup _ ≤ GalLab g ℓ →
    let δ := aeval (ℓ ⟨0, by omega⟩ : ℂ) d
    δ ≠ 0 → (¬ ∃ y ∈ IntermediateField.adjoin ℚ {(ℓ ⟨0, by omega⟩ : ℂ)}, y ^ 2 = δ) →
    δ ∉ Set.range (algebraMap ℚ ℂ) →
    (relModule ℓ d = {0} ∨ relModule ℓ d = {0, 1} ∨ relModule ℓ d = {v | ∑ i, v i = 0} ∨
        relModule ℓ d = Set.univ) ∧
      ∀ s : ℂ, s ^ 2 = δ →
        Nat.card (minpoly ℚ s).Gal * Nat.card (relModule ℓ d) =
          Nat.card (GalLab g ℓ) * 2 ^ g.natDegree

/-- **Theorem B** with the program `prog` of part (b). -/
def TheoremBFor (prog : (g : ℤ[X]) → List (ℚ × ℚ) → ℚ[X] → GProg ℕ) : Prop :=
  TheoremBPartA ∧ IsThmBAlg prog

theorem theoremB_of {prog : (g : ℤ[X]) → List (ℚ × ℚ) → ℚ[X] → GProg ℕ} (h : TheoremBFor prog)
    (hS : SizeHyp) : TheoremB :=
  ⟨h.1, thmBSpec_of h.2 hS⟩

/-! ### The named programs of the paper -/

/-- The named programs of the paper's algorithmic statements, as WP-9 assembles them. -/
structure PaperAlgorithms where
  /-- Theorem A (and Theorem 1.1) -/
  algA : TheoremAProg
  /-- Theorem A3 -/
  algA3 : TheoremA3Prog
  /-- Theorem A4, indexed by the cutoff constant -/
  algA4 : ℕ → TheoremA4Prog
  /-- Proposition 1.2, the reduction to primitive groups -/
  red12 : ℕ → PrimProg → PrimProg
  /-- Proposition 1.3, indexed by `C` -/
  prog13 : Prop13Prog
  /-- Proposition 1.3, the check of the chain hypothesis -/
  check13 : ℕ → ℤ[X] → GProg Bool
  /-- Theorem B (b) -/
  thmB : (g : ℤ[X]) → List (ℚ × ℚ) → ℚ[X] → GProg ℕ

/-- All algorithmic statements hold for the named programs. -/
def PaperAlgorithms.Correct (P : PaperAlgorithms) : Prop :=
  Theorem11For P.algA ∧ IsTheoremA3Alg P.algA3 ∧ IsTheoremA4Alg P.algA4 ∧ IsProp12Alg P.red12 ∧
    IsProp13Alg P.prog13 P.check13 ∧ TheoremBFor P.thmB

/-- The statements of `Statements.lean` follow from the statements about named programs. -/
theorem PaperAlgorithms.statements {P : PaperAlgorithms} (h : P.Correct) (hS : SizeHyp) :
    TheoremA ∧ Theorem11 ∧ TheoremA3 ∧ TheoremA4 ∧ Prop12 ∧ Prop13 ∧ TheoremB :=
  ⟨theoremA_of h.1.1.1 hS, theorem11_of h.1 hS, theoremA3_of h.2.1 hS, theoremA4_of h.2.2.1 hS,
    prop12_of h.2.2.2.1 hS, prop13_of h.2.2.2.2.1 hS, theoremB_of h.2.2.2.2.2 hS⟩

end

end GaloisGroups.E2E
