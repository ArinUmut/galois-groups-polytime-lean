import Mathlib
import GaloisGroups.E2E.Interface.Contracts2
import GaloisGroups.E2E.Interface.Statements2
import GaloisGroups.E2E.Main.GiantRelProg
import GaloisGroups.E2E.Primitive.LiteratureExt

/-!
# Contracts and specifications for `GaloisGroups/E2E/Primitive/`

Defines:
* `NFSubProg` and `CitedNFSubAlg`: cited number-field subroutines beyond `Level0Spec` and
  `IsRootStageAlg` (H. Cohen, *A Course in Computational Algebraic Number Theory*, GTM 138,
  Springer 1993; [Len83, Lan85]).
* Per-phase O'Nan–Scott branch contracts (`IsHSBranchAlg`, `IsSDBranchAlg`, `IsTWBranchAlg`,
  `IsHCBranchAlg`, `IsCDBranchAlg`, `IsPABranchAlg`, `IsHABranchAlg`, `IsASBranchAlg` and
  QRH-free variants).
* Top-level primitive polynomial-time contracts: `PrimitiveClausesOn`, `IsPrimitivePolyOn`,
  `IsPrimitivePolyAlg`, `IsPrimitivePolyQRHFreeOn`, `IsPrimitivePolyQRHFreeAlg`,
  `PrimitiveTheoremAClauses`, `IsPrimitiveMainTheoremA`.
* Bridge lemmas connecting `IsPrimitivePolyAlg` to `PrimitiveAlgorithmSized` / `IsProp12Alg`
  and `IsPrimitiveMainTheoremA` to `TheoremAFor` / `TheoremA`.
-/

noncomputable section

namespace GaloisGroups.E2E

open Polynomial Equiv MulAction

/-! ### Cited number-field subroutines -/

/-- Additional standard number-field subroutines beyond `Level0Spec` (`Oracles.lean`) and
`IsRootStageAlg` (`Main/GiantRelProg.lean`), following Cohen GTM 138 (1993) and [Len83, Lan85]. -/
structure NFSubProg where
  /-- Adjoin a root `α` of a monic irreducible `h ∈ K[X]` isolated by complex approximation `z`,
  returning `(K', embK, coordα)` where `K'` presents `K(α)`, `embK` represents `K.gen`, and
  `coordα` represents `α` in the power basis of `K'.gen`. -/
  primElt : NFData → NFPoly → (ℚ × ℚ) → GProg (NFData × List ℚ × List ℚ)
  /-- Minimal polynomial over `F` of an element `c` of `K` (with `F ≤ K` via `embF`). -/
  minPoly : NFData → NFData → List ℚ → List ℚ → GProg NFPoly
  /-- Norm polynomial `N_{K/F}(g) ∈ F[X]` of a monic `g ∈ K[X]` (with `F ≤ K` via `embF`). -/
  normPoly : NFData → NFData → List ℚ → NFPoly → GProg NFPoly

/-- **Cited number-field subroutine contract** (H. Cohen, *A Course in Computational Algebraic
Number Theory*, GTM 138, Springer 1993, §3.3, §4.5; B. M. Trager 1976; [Len83, Lan85]; [Pan02]):
each operation of `nf : NFSubProg` satisfies its algebraic specification and runs with polynomial
cost and polynomial output size under `Level0Spec` and `AnsSizeBound`. -/
def CitedNFSubAlg (nf : NFSubProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    -- (1) `primElt`: primitive element & embeddings for `K(α)`
    (∀ (K : NFData) (h : NFPoly) (z : ℚ × ℚ) (α : ℂ),
      K.Valid → (h.toK K).Monic → Irreducible (h.toK K) → α ∈ (h.toK K).rootSet ℂ →
      (∀ β ∈ (h.toK K).rootSet ℂ, β ≠ α → 3 * ‖toC z - α‖ < ‖α - β‖) →
      let out := (nf.primElt K h z).run O
      out.1.Valid ∧
      out.1.field = (IntermediateField.adjoin K.field ({α} : Set ℂ)).restrictScalars ℚ ∧
      eltVal out.1 out.2.1 = K.gen ∧
      eltVal out.1 out.2.2 = α) ∧
    -- (2) `minPoly`: monic irreducible minimal polynomial over `F` of `eltVal K c`
    (∀ (F K : NFData) (embF c : List ℚ),
      F.Valid → K.Valid → eltVal K embF = F.gen →
      let g := (nf.minPoly F K embF c).run O
      (g.toK F).Monic ∧ Irreducible (g.toK F) ∧
        Polynomial.aeval (eltVal K c) (g.toC F) = 0) ∧
    -- (3) `normPoly`: norm `N_{K/F}(g)` over `F`
    (∀ (F K : NFData) (embF : List ℚ) (g : NFPoly)
        (_hF : F.Valid) (_hK : K.Valid) (hemb : eltVal K embF = F.gen), (g.toK K).Monic →
      let hmem : F.gen ∈ K.field := hemb ▸ eltVal_mem K embF
      let N := (nf.normPoly F K embF g).run O
      (N.toK F).Monic ∧
        ∃ S : Finset (K.field →ₐ[ℚ] ℂ),
          (∀ σ : K.field →ₐ[ℚ] ℂ, σ ∈ S ↔ (σ ⟨F.gen, hmem⟩ : ℂ) = F.gen) ∧
          N.toC F = ∏ σ ∈ S, (g.toK K).map σ.toRingHom) ∧
    -- (4) Polynomial cost and output size bounds
    (AnsSizeBound O → ∃ C : ℕ,
      (∀ K h z,
        let out := (nf.primElt K h z).run O
        (nf.primElt K h z).cost O ≤ C * (K.size + h.size + approxSize z + 2) ^ C ∧
        out.1.size + listSize out.2.1 + listSize out.2.2 ≤
          C * (K.size + h.size + approxSize z + 2) ^ C) ∧
      (∀ F K embF c,
        (nf.minPoly F K embF c).cost O ≤
          C * (F.size + K.size + listSize embF + listSize c + 2) ^ C ∧
        ((nf.minPoly F K embF c).run O).size ≤
          C * (F.size + K.size + listSize embF + listSize c + 2) ^ C) ∧
      (∀ F K embF g,
        (nf.normPoly F K embF g).cost O ≤
          C * (F.size + K.size + listSize embF + g.size + 2) ^ C ∧
        ((nf.normPoly F K embF g).run O).size ≤
          C * (F.size + K.size + listSize embF + g.size + 2) ^ C))

/-! ### Per-phase O'Nan–Scott branch contracts -/

/-- Branch contract for type `HS` (Holomorph Simple, QRH-free). -/
def IsHSBranchAlg (prog : BranchProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (Literature → PrimitiveLiterature → ∀ f a ℓ, GoodInput f a ℓ → IsPrimitiveGal f →
      (∀ gens, (prog f a).run O = some gens → genGroup gens = GalLab f ℓ) ∧
      (IsHSType (GalLab f ℓ) → ∃ gens, (prog f a).run O = some gens)) ∧
    (AnsSizeBound O → ∃ K : ℕ, ∀ f a, (prog f a).cost O ≤ K * (inSize f a + 2) ^ K)

/-- Branch contract for type `SD` (Simple Diagonal, QRH-free). -/
def IsSDBranchAlg (prog : BranchProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (Literature → PrimitiveLiterature → ∀ f a ℓ, GoodInput f a ℓ → IsPrimitiveGal f →
      (∀ gens, (prog f a).run O = some gens → genGroup gens = GalLab f ℓ) ∧
      (IsSDType (GalLab f ℓ) → ∃ gens, (prog f a).run O = some gens)) ∧
    (AnsSizeBound O → ∃ K : ℕ, ∀ f a, (prog f a).cost O ≤ K * (inSize f a + 2) ^ K)

/-- Branch contract for type `TW` (Twisted Wreath, QRH-free). -/
def IsTWBranchAlg (prog : BranchProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (Literature → PrimitiveLiterature → ∀ f a ℓ, GoodInput f a ℓ → IsPrimitiveGal f →
      (∀ gens, (prog f a).run O = some gens → genGroup gens = GalLab f ℓ) ∧
      (IsTWType (GalLab f ℓ) → ∃ gens, (prog f a).run O = some gens)) ∧
    (AnsSizeBound O → ∃ K : ℕ, ∀ f a, (prog f a).cost O ≤ K * (inSize f a + 2) ^ K)

/-- Branch contract for type `HC` (Holomorph Compound, QRH-free). -/
def IsHCBranchAlg (prog : BranchProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (Literature → PrimitiveLiterature → ∀ f a ℓ, GoodInput f a ℓ → IsPrimitiveGal f →
      (∀ gens, (prog f a).run O = some gens → genGroup gens = GalLab f ℓ) ∧
      (IsHCType (GalLab f ℓ) → ∃ gens, (prog f a).run O = some gens)) ∧
    (AnsSizeBound O → ∃ K : ℕ, ∀ f a, (prog f a).cost O ≤ K * (inSize f a + 2) ^ K)

/-- Branch contract for type `CD` (Compound Diagonal, QRH-free). -/
def IsCDBranchAlg (prog : BranchProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (Literature → PrimitiveLiterature → ∀ f a ℓ, GoodInput f a ℓ → IsPrimitiveGal f →
      (∀ gens, (prog f a).run O = some gens → genGroup gens = GalLab f ℓ) ∧
      (IsCDType (GalLab f ℓ) → ∃ gens, (prog f a).run O = some gens)) ∧
    (AnsSizeBound O → ∃ K : ℕ, ∀ f a, (prog f a).cost O ≤ K * (inSize f a + 2) ^ K)

/-- Branch contract for type `PA` (Product Action, QRH-free) restricted to a subfamily `P`. -/
def IsPABranchAlg (P : ∀ f : ℤ[X], Labelling f → Prop) (prog : BranchProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (AutAlternating → Literature → PrimitiveLiterature →
      ∀ f a ℓ, GoodInput f a ℓ → IsPrimitiveGal f →
        (∀ gens, (prog f a).run O = some gens → genGroup gens = GalLab f ℓ) ∧
        (IsPAType (GalLab f ℓ) → P f ℓ → ∃ gens, (prog f a).run O = some gens)) ∧
    (AnsSizeBound O → ∃ K : ℕ, ∀ f a, (prog f a).cost O ≤ K * (inSize f a + 2) ^ K)

/-- Branch contract for type `HA` (Affine, with QRH cutoff) restricted to a subfamily `P`. -/
def IsHABranchAlg (P : ∀ f : ℤ[X], Labelling f → Prop) (prog : ℕ → BranchProg) : Prop :=
  SymplecticTransvectionsGenerate → Literature → PrimitiveLiterature → AnalyticLiterature →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → QRH δ →
      ∃ c : ℕ, ∀ O : GOracle, Level0Spec O →
        (∀ f a ℓ, GoodInput f a ℓ → IsPrimitiveGal f →
          (∀ gens, (prog c f a).run O = some gens → genGroup gens = GalLab f ℓ) ∧
          (IsAffineType (GalLab f ℓ) → P f ℓ → ∃ gens, (prog c f a).run O = some gens)) ∧
        (AnsSizeBound O → ∃ K : ℕ, ∀ f a, (prog c f a).cost O ≤ K * (inSize f a + 2) ^ K)

/-- QRH-free branch contract for affine subfamilies `P` (`F3.alt`, poly-order, 3-trans,
imprimitive `HA` components). -/
def IsHABranchQRHFreeAlg (P : ∀ f : ℤ[X], Labelling f → Prop) (prog : BranchProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (Literature → PrimitiveLiterature → ∀ f a ℓ, GoodInput f a ℓ → IsPrimitiveGal f →
      (∀ gens, (prog f a).run O = some gens → genGroup gens = GalLab f ℓ) ∧
      (IsAffineType (GalLab f ℓ) → P f ℓ → ∃ gens, (prog f a).run O = some gens)) ∧
    (AnsSizeBound O → ∃ K : ℕ, ∀ f a, (prog f a).cost O ≤ K * (inSize f a + 2) ^ K)

/-- Branch contract for type `AS` (Almost Simple, with QRH cutoff) restricted to a subfamily `P`. -/
def IsASBranchAlg (P : ∀ f : ℤ[X], Labelling f → Prop) (prog : ℕ → BranchProg) : Prop :=
  SymplecticTransvectionsGenerate → AutAlternating → Literature → PrimitiveLiterature →
    AnalyticLiterature →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → QRH δ →
      ∃ c : ℕ, ∀ O : GOracle, Level0Spec O →
        (∀ f a ℓ, GoodInput f a ℓ → IsPrimitiveGal f →
          (∀ gens, (prog c f a).run O = some gens → genGroup gens = GalLab f ℓ) ∧
          (IsAlmostSimple (GalLab f ℓ) → P f ℓ → ∃ gens, (prog c f a).run O = some gens)) ∧
        (AnsSizeBound O → ∃ K : ℕ, ∀ f a, (prog c f a).cost O ≤ K * (inSize f a + 2) ^ K)

/-- QRH-free branch contract for almost simple subfamilies `P` (giants, 3-trans, non-standard
`b ≤ 7`, `F1`, `G5`). -/
def IsASBranchQRHFreeAlg (P : ∀ f : ℤ[X], Labelling f → Prop) (prog : BranchProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (AutAlternating → Literature → PrimitiveLiterature →
      ∀ f a ℓ, GoodInput f a ℓ → IsPrimitiveGal f →
        (∀ gens, (prog f a).run O = some gens → genGroup gens = GalLab f ℓ) ∧
        (IsAlmostSimple (GalLab f ℓ) → P f ℓ → ∃ gens, (prog f a).run O = some gens)) ∧
    (AnsSizeBound O → ∃ K : ℕ, ∀ f a, (prog f a).cost O ≤ K * (inSize f a + 2) ^ K)

/-! ### Top-level primitive polynomial-time contracts -/

/-- Correctness on primitive inputs satisfying `P` and polynomial cost for a single `PrimProg`. -/
def PrimitiveClausesOn (P : ∀ f : ℤ[X], Labelling f → Prop) (prog : PrimProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (∀ f a ℓ, GoodInput f a ℓ → IsPrimitiveGal f → P f ℓ →
      genGroup ((prog f a).run O) = GalLab f ℓ) ∧
    (AnsSizeBound O → ∃ K : ℕ, ∀ f a, (prog f a).cost O ≤ K * (inSize f a + 2) ^ K)

/-- A family `prog : ℕ → PrimProg` runs in `poly(n, s)` on the primitive subfamily `P` under
published literature hypotheses and QRH. -/
def IsPrimitivePolyOn (P : ∀ f : ℤ[X], Labelling f → Prop) (prog : ℕ → PrimProg) : Prop :=
  SymplecticTransvectionsGenerate → AutAlternating → Literature → PrimitiveLiterature →
    AnalyticLiterature →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → QRH δ →
      ∃ c : ℕ, PrimitiveClausesOn P (prog c)

/-- Full primitive polynomial-time contract (`P := True`). -/
def IsPrimitivePolyAlg (prog : ℕ → PrimProg) : Prop :=
  IsPrimitivePolyOn (fun _ _ => True) prog

/-- QRH-free polynomial-time contract on a primitive subfamily `P`. -/
def IsPrimitivePolyQRHFreeOn (P : ∀ f : ℤ[X], Labelling f → Prop) (prog : PrimProg) : Prop :=
  SymplecticTransvectionsGenerate → AutAlternating → Literature → PrimitiveLiterature →
    PrimitiveClausesOn P prog

/-- The O'Nan–Scott subfamily proved QRH-free in `poly(n, s)`: `HS`, `SD`, `TW`, `HC`, `CD`,
Cameron groups (`m ≥ 5`), 3-transitive groups, giants, polynomial-order primitive groups
(`|G| ≤ n^8`), and non-standard almost simple groups (`b(G) ≤ 7`). -/
def QRHFreePrimitive (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  IsHSType (GalLab f ℓ) ∨
  IsSDType (GalLab f ℓ) ∨
  IsTWType (GalLab f ℓ) ∨
  IsHCType (GalLab f ℓ) ∨
  IsCDType (GalLab f ℓ) ∨
  IsCameronGroup (GalLab f ℓ) ∨
  IsGiant (GalLab f ℓ) ∨
  IsKTransitiveGal f 3 ∨
  Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 8 ∨
  (IsAlmostSimple (GalLab f ℓ) ∧ ¬ IsStandardAS (GalLab f ℓ))

/-- QRH-free primitive polynomial-time contract on `QRHFreePrimitive`. -/
def IsPrimitivePolyQRHFreeAlg (prog : PrimProg) : Prop :=
  IsPrimitivePolyQRHFreeOn QRHFreePrimitive prog

/-- Polynomial-time `TheoremAProg` clauses (decides primitivity, returns root approximations,
generators on those labels, and `|G|`, all at polynomial cost `K * (polySize f + 2) ^ K`). -/
def PrimitiveTheoremAClauses (prog : TheoremAProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (∀ f, InputOK f →
      (((prog f).run O).primitive = true ↔ IsPrimitiveGal f) ∧
      (IsPrimitiveGal f → ∃ ℓ : Labelling f, LabelledBy (fQ f) ((prog f).run O).approx ℓ ∧
        genGroup ((prog f).run O).gens = GalLab f ℓ ∧
        ((prog f).run O).order = Nat.card (GalLab f ℓ))) ∧
    (AnsSizeBound O → ∃ K : ℕ, ∀ f, (prog f).cost O ≤ K * (polySize f + 2) ^ K)

/-- Main Theorem A strengthening: a `TheoremAProg` family achieving `poly(n, s)` on every
`InputOK f` under published literature hypotheses and QRH. -/
def IsPrimitiveMainTheoremA (prog : ℕ → TheoremAProg) : Prop :=
  SymplecticTransvectionsGenerate → AutAlternating → Literature → PrimitiveLiterature →
    AnalyticLiterature →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → QRH δ →
      ∃ c : ℕ, PrimitiveTheoremAClauses (prog c)

/-! ### Bridge lemmas -/

/-- `PrimitiveClausesOn (fun _ _ => True) prog` immediately gives `PrimitiveAlgorithmSized prog`. -/
theorem primitiveAlgorithmSized_of_clauses {prog : PrimProg}
    (h : PrimitiveClausesOn (fun _ _ => True) prog) :
    PrimitiveAlgorithmSized prog := fun O hO =>
  ⟨fun f a ℓ hg hp => (h O hO).1 f a ℓ hg hp trivial, (h O hO).2⟩

/-- `IsPrimitivePolyAlg` supplies `PrimitiveAlgorithmSized (prog c)` for `IsProp12Alg` under
the explicit literature and QRH hypotheses. -/
theorem primitiveAlgorithmSized_of_primitivePolyAlg {prog : ℕ → PrimProg}
    (h : IsPrimitivePolyAlg prog) (hSG : SymplecticTransvectionsGenerate)
    (hAut : AutAlternating) (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    (hAn : AnalyticLiterature) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hQRH : QRH δ) :
    ∃ c : ℕ, PrimitiveAlgorithmSized (prog c) := by
  obtain ⟨c, hc⟩ := h hSG hAut hLit hPrimLit hAn δ hδ hδ' hQRH
  exact ⟨c, primitiveAlgorithmSized_of_clauses hc⟩

/-- Direct bridge to `IsProp12Alg`: instantiating `red` with `prog c_prim` yields
`Prop12Clauses` (`2^{O(k)} poly(size)` for arbitrary irreducible polynomials). -/
theorem prop12Clauses_of_primitivePolyAlg {red : ℕ → PrimProg → PrimProg}
    (hred : IsProp12Alg red) {prog : ℕ → PrimProg} (h : IsPrimitivePolyAlg prog)
    (hSG : SymplecticTransvectionsGenerate) (hAut : AutAlternating) (hLit : Literature)
    (hPrimLit : PrimitiveLiterature) (hAn : AnalyticLiterature)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hQRH : QRH δ) :
    ∃ c_prim c_12 : ℕ, Prop12Clauses (red c_12 (prog c_prim)) := by
  obtain ⟨c_prim, hc_prim⟩ :=
    primitiveAlgorithmSized_of_primitivePolyAlg h hSG hAut hLit hPrimLit hAn hδ hδ' hQRH
  obtain ⟨c_12, hc_12⟩ := hred δ hδ hδ' hQRH hAn hLit (prog c_prim) hc_prim
  exact ⟨c_prim, c_12, hc_12⟩

/-- Monotonicity of `IsPrimitivePolyOn` with respect to the subfamily predicate `P`. -/
theorem primitivePolyOn_mono {P Q : ∀ f : ℤ[X], Labelling f → Prop}
    (hQP : ∀ f ℓ, Q f ℓ → P f ℓ) {prog : ℕ → PrimProg} (h : IsPrimitivePolyOn P prog) :
    IsPrimitivePolyOn Q prog := by
  intro hSG hAut hLit hPrimLit hAn δ hδ hδ' hQRH
  obtain ⟨c, hc⟩ := h hSG hAut hLit hPrimLit hAn δ hδ hδ' hQRH
  exact ⟨c, fun O hO => ⟨fun f a ℓ hg hp hq => (hc O hO).1 f a ℓ hg hp (hQP f ℓ hq), (hc O hO).2⟩⟩

/-- Monotonicity of `IsPrimitivePolyQRHFreeOn` with respect to the subfamily predicate `P`. -/
theorem primitivePolyQRHFreeOn_mono {P Q : ∀ f : ℤ[X], Labelling f → Prop}
    (hQP : ∀ f ℓ, Q f ℓ → P f ℓ) {prog : PrimProg} (h : IsPrimitivePolyQRHFreeOn P prog) :
    IsPrimitivePolyQRHFreeOn Q prog := by
  intro hSG hAut hLit hPrimLit O hO
  exact ⟨fun f a ℓ hg hp hq => (h hSG hAut hLit hPrimLit O hO).1 f a ℓ hg hp (hQP f ℓ hq),
    (h hSG hAut hLit hPrimLit O hO).2⟩

/-- `PrimitiveTheoremAClauses` implies `TheoremAFor` (polynomial cost is bounded by
quasipolynomial cost). -/
theorem theoremAFor_of_primitiveTheoremAClauses {prog : TheoremAProg}
    (h : PrimitiveTheoremAClauses prog) : TheoremAFor prog := by
  intro O hO
  refine ⟨fun _ _ f hf => (h O hO).1 f hf, fun hA => ?_⟩
  obtain ⟨K, hK⟩ := (h O hO).2 hA
  refine ⟨K, fun f => (hK f).trans ?_⟩
  refine Nat.mul_le_mul_left K (Nat.pow_le_pow_right (by omega) ?_)
  exact Nat.le_mul_of_pos_right K (Nat.succ_pos _)

/-- `IsPrimitiveMainTheoremA` implies `TheoremA` under the explicit literature, QRH, and
`SizeHyp` hypotheses. -/
theorem theoremA_of_primitiveMainTheoremA {prog : ℕ → TheoremAProg}
    (h : IsPrimitiveMainTheoremA prog) (hSG : SymplecticTransvectionsGenerate)
    (hAut : AutAlternating) (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    (hAn : AnalyticLiterature) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hQRH : QRH δ)
    (hS : SizeHyp) : TheoremA := by
  obtain ⟨c, hc⟩ := h hSG hAut hLit hPrimLit hAn δ hδ hδ' hQRH
  exact theoremA_of (theoremAFor_of_primitiveTheoremAClauses hc) hS

end GaloisGroups.E2E

end
