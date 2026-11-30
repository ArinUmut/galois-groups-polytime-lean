import Mathlib
import GaloisGroups.E2E.Interface.Contracts
import GaloisGroups.E2E.Interface.SLP

/-!
# Revised contracts: algorithmic contracts about named programs (WP-0b)

`Contracts.lean` states algorithmic contracts as `∃ prog, ∀ O, Level0Spec O → correct ∧ cost`. Since
`Prog.pure` accepts any Lean term, a program that asks nothing and returns the answer by choice meets
every such contract at cost `0`. The revision follows the computability audit of
`E2E.Interface.Computable`:

* an algorithmic contract is a predicate `IsXAlg prog` on a program passed as a parameter;
* the program that discharges it is a named definition, checked by `#assert_computable`, whose
  docstring lists its uncharged local steps;
* a branch program that calls subroutines takes them as parameters (as `algA3` does), and its
  contract assumes `IsXAlg` of the parameters.

Answer sizes. `Level0Spec O` bounds the cost of each query by the size of the query, but no
specification bounds the size of an answer, and later queries are built from answers (approximating
the roots of a factor returned by `factorQ`, of the field `μM` returned by Landau). So the cost
clauses are stated under the additional hypothesis `AnsSizeBound O` (answers of size polynomial in
the query; the cited subroutines write at most as many symbols as their running time), and the
correctness clauses under `Level0Spec O` alone:
`∀ O, Level0Spec O → correct ∧ (AnsSizeBound O → ∃ K, cost ≤ …)`. With `SizeHyp`
(`Level0Spec O → AnsSizeBound O` for all `O`) each predicate gives the contract of `Contracts.lean`
(`xSpec_of`), which checks that the correctness and cost clauses are those of `Contracts.lean`.

Expressions given by straight-line programs are measured by `size + deg` (`SLP.size`,
`SLP.deg`): the size alone does not bound the values (`n` squarings give `2^{2^n}`), the degree does
(`SLP.norm_values_le_deg`).

A program that depends on a constant of the literature (the Chebotarev bound under QRH) is a family
`prog : ℕ → …` of named programs, and the contract quantifies the constant existentially:
`∃ c, IsXAlg (prog c)`.

Contents.

* Answer sizes: `landauOutSize`, `ansSize`, `AnsSizeBound` (the definitions of WP-1b's
  `CostLib.lean`), `SizeHyp`.
* Straight-line expressions: `slpVal`, `slpMeasure`, `slpVal_eq_exprVal`, `slpVal_relabel`,
  `slpVal_relabel_eq_exprVal_rename`.
* `IsSymPolySLPAlg` (`SymPolySpec` with expressions given as SLPs, output size and cost polynomial in
  their size and degree).
* `ApproxLabels`, `IsLabelledResolventAlg`, `IsLandauLabSepAlg` (requests of WP-2b, with the SLP
  measure; Landau returns the list of all elements of the group, so its order is the length),
  `genGroup_eq_and_card_of_elements`, and the cap `landauCap` with `run_landauCap_of_le`,
  `cost_landauCap_le`.
* WP-1 contracts as predicates: `IsStabOrbitsAlg`, `IsResolventOrbitsAlg`,
  `IsResolventTupleOrbitsAlg`, `IsGiantTestAlg`, `IsGiantTestRelAlg`, `IsSymPolyAlg`,
  `IsMatchLabelAlg`, `IsLandauLabAlg`, `IsLandauLabRelAlg`, `IsPrimitivityTestAlg`.
* Branches of Theorems A, A3 and A4: `IsCameronBranchAlg`, `IsA3BranchAlg`, `IsRecognitionAlg`,
  `OuterClauses`, `IsOuterAlg`.
* WP-8: `IsThmBAlg`.
* `xSpec_of` for each predicate with a counterpart in `Contracts.lean`.
-/

namespace GaloisGroups.E2E

open Polynomial Equiv

noncomputable section

/-! ### Answer sizes -/

/-- Size of a Landau output. -/
def landauOutSize (out : LandauOut) : ℕ :=
  polySize out.μM + listSize out.embK + (out.roots.map listSize).sum +
    permListSize out.roots.length out.perms

/-- Size of an oracle answer. -/
def ansSize : (q : Query) → q.Ans → ℕ
  | .approxRoots _ _, a => approxListSize a
  | .factorQ _, l => ((l : List ℤ[X]).map polySize).sum + 1
  | .factorNF _ _, l => ((l : List NFPoly).map NFPoly.size).sum + 1
  | .landau _ _ _, o => match (o : Option LandauOut) with
    | none => 1
    | some out => landauOutSize out
  | .subfieldChain _, l => ((l : List (List ℚ)).map listSize).sum + 1
  | .cartesianFactor _, _ => 1
  | .finiteField _ _, g => polySize (g : ℤ[X])
  | .ffRoots _ _ _, l => ((l : List ℤ[X]).map polySize).sum + 1
  | .factorRefine _, l => ((l : List ℕ).map fun a => Nat.size a + 1).sum + 1
  | .prim _, _ => 1

/-- **Answer sizes.** Every answer has size at most `K (size q + 2)^K`. A subroutine running in
time `T` writes at most `T` symbols, so the running times cited for `Level0Spec` bound the answer
sizes; it is a separate hypothesis because `Level0Spec` bounds the cost of a query, not the size of
its answer. -/
def AnsSizeBound (O : GOracle) : Prop :=
  ∃ K : ℕ, ∀ q : Query, ansSize q (O.ans q) ≤ K * (q.size + 2) ^ K

/-- Every oracle meeting `Level0Spec` has answers of polynomial size. Used only to compare the
revised predicates with the contracts of `Contracts.lean`. -/
def SizeHyp : Prop := ∀ O : GOracle, Level0Spec O → AnsSizeBound O

/-! ### Straight-line expressions in the labelled roots -/

/-- The value of a straight-line program at the labelled roots. -/
def slpVal {f : ℤ[X]} (ℓ : Labelling f) (P : SLP f.natDegree) : ℂ := P.eval fun i => (ℓ i : ℂ)

/-- The measure of a straight-line expression in the cost bounds: size plus degree. -/
def slpMeasure {n : ℕ} (P : SLP n) : ℕ := P.size + P.deg

theorem slpVal_eq_exprVal {f : ℤ[X]} (ℓ : Labelling f) (P : SLP f.natDegree) :
    slpVal ℓ P = exprVal ℓ P.toMvPolynomial := by
  unfold slpVal exprVal
  rw [SLP.aeval_toMvPolynomial]

theorem slpVal_relabel {f : ℤ[X]} (ℓ : Labelling f) (P : SLP f.natDegree)
    (π : Perm (Fin f.natDegree)) : slpVal ℓ (P.relabel π) = P.eval fun i => (ℓ (π i) : ℂ) := by
  unfold slpVal
  rw [SLP.eval_relabel]
  rfl

/-- Renaming the variables of an SLP along `π` is renaming its polynomial. -/
theorem slpVal_relabel_eq_exprVal_rename {f : ℤ[X]} (ℓ : Labelling f) (P : SLP f.natDegree)
    (π : Perm (Fin f.natDegree)) :
    slpVal ℓ (P.relabel π) = exprVal ℓ (MvPolynomial.rename π P.toMvPolynomial) := by
  rw [slpVal_eq_exprVal, SLP.toMvPolynomial_relabel]

/-! ### WP-1: symmetric polynomials and labelled resolvents with the SLP measure -/

/-- Programs computing `∏_j (X - E_j(α))` from straight-line expressions. -/
abbrev SymPolySLPProg : Type :=
  (f : ℤ[X]) → List (ℚ × ℚ) → List (SLP f.natDegree) → GProg ℤ[X]

/-- **`SymPolySpec` with straight-line expressions** (B.6–B.8). For a list `E` of straight-line
programs whose multiset of values at the labelled roots is `G`-stable, the program returns the
integer polynomial `∏_j (X - E_j(α))`; its output size and its cost are polynomial in
`n + inSize f a + Σ_j (size E_j + deg E_j)`. -/
def IsSymPolySLPAlg (prog : SymPolySLPProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (∀ f a ℓ (E : List (SLP f.natDegree)), GoodInput f a ℓ →
      (∀ π ∈ GalLab f ℓ, (E.map fun P => slpVal ℓ (P.relabel π) : Multiset ℂ) =
        (E.map (slpVal ℓ) : Multiset ℂ)) →
      ((prog f a E).run O).map (Int.castRingHom ℂ) = (E.map fun P => X - C (slpVal ℓ P)).prod) ∧
    (AnsSizeBound O → ∃ K : ℕ,
      (∀ f a E, polySize ((prog f a E).run O) ≤
        K * (f.natDegree + inSize f a + (E.map slpMeasure).sum + 2) ^ K) ∧
      ∀ f a E, (prog f a E).cost O ≤
        K * (f.natDegree + inSize f a + (E.map slpMeasure).sum + 2) ^ K)

/-- Approximations `b` label the values `v` (`b_i` strictly closer to `v_i` than to every other
`v_j`), as in `LabelledBy`. (The definition of WP-2b's `Steps.lean`.) -/
def ApproxLabels {N : ℕ} (b : List (ℚ × ℚ)) (v : Fin N → ℂ) : Prop :=
  b.length = N ∧ ∀ i j : Fin N, i ≠ j →
    ‖toC (b.getD i (0, 0)) - v i‖ < ‖toC (b.getD i (0, 0)) - v j‖

/-- Programs computing labelled resolvents from straight-line expressions. -/
abbrev LabelledResolventProg : Type :=
  (f : ℤ[X]) → List (ℚ × ℚ) → (N : ℕ) → (Fin N → SLP f.natDegree) →
    GProg (Option (ℤ[X] × List (ℚ × ℚ)))

/-- **Labelled resolvents** (B.6–B.8, Lemma 2.5; request of WP-2b, with the SLP measure). For
straight-line expressions `E_0, …, E_{N-1}` whose multiset of values is `G`-stable, the program
returns `none` iff two values coincide, and otherwise the integer polynomial `∏_j (X - E_j(α))` with
approximations labelling its roots by the indices `j`; output size and cost are polynomial in
`n + inSize f a + N + Σ_j (size E_j + deg E_j)`. -/
def IsLabelledResolventAlg (prog : LabelledResolventProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (∀ f a ℓ (N : ℕ) (E : Fin N → SLP f.natDegree), GoodInput f a ℓ →
      (∀ π ∈ GalLab f ℓ,
        (Finset.univ.val.map fun j => slpVal ℓ ((E j).relabel π)) =
          Finset.univ.val.map fun j => slpVal ℓ (E j)) →
      ((prog f a N E).run O = none ↔ ¬ Function.Injective fun j => slpVal ℓ (E j)) ∧
      ∀ H b, (prog f a N E).run O = some (H, b) →
        H.map (Int.castRingHom ℂ) = ∏ j, (X - C (slpVal ℓ (E j))) ∧
        ApproxLabels b fun j => slpVal ℓ (E j)) ∧
    (AnsSizeBound O → ∃ K : ℕ,
      (∀ f a N E H b, (prog f a N E).run O = some (H, b) →
        polySize H + approxListSize b ≤
          K * (f.natDegree + inSize f a + N + ∑ j, slpMeasure (E j) + 2) ^ K) ∧
      ∀ f a N E, (prog f a N E).cost O ≤
        K * (f.natDegree + inSize f a + N + ∑ j, slpMeasure (E j) + 2) ^ K)

/-- Programs for Landau's algorithm on labelled roots. -/
abbrev LandauLabProg : Type :=
  (g : ℤ[X]) → List (ℚ × ℚ) → ℕ → GProg (Option (List (Perm (Fin g.natDegree))))

/-- **Landau's algorithm on labelled roots of a separable polynomial** (Theorem 2.1 with B.12;
request of WP-2b). For `g` monic and separable over `ℚ`, roots labelled by `a`, and `b ≥ 1`: if
`|G| ≤ b`, the program returns the list of all elements of `G`, each once; if `|G| > b`, `none`.
Output length and cost are polynomial in `b + inSize g a`. Returning the elements (as [Len92]
does) makes `|G|` computable as a length. -/
def IsLandauLabSepAlg (prog : LandauLabProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (∀ g a (ℓ : Labelling g) b, g.Monic → (fQ g).Separable → LabelledBy (fQ g) a ℓ → 1 ≤ b →
      (Nat.card (GalLab g ℓ) ≤ b → ∃ els, (prog g a b).run O = some els ∧ els.Nodup ∧
        ∀ π, π ∈ els ↔ π ∈ GalLab g ℓ) ∧
      (b < Nat.card (GalLab g ℓ) → (prog g a b).run O = none)) ∧
    (AnsSizeBound O → ∃ K : ℕ,
      (∀ g a b els, (prog g a b).run O = some els → els.length ≤ K * (b + inSize g a + 2) ^ K) ∧
      ∀ g a b, (prog g a b).cost O ≤ K * (b + inSize g a + 2) ^ K)

/-- The elements returned by `IsLandauLabSepAlg` generate `G`, and their number is `|G|`. -/
theorem genGroup_eq_and_card_of_elements {n : ℕ} {G : Subgroup (Perm (Fin n))}
    {els : List (Perm (Fin n))} (hnd : els.Nodup) (hmem : ∀ π, π ∈ els ↔ π ∈ G) :
    genGroup els = G ∧ Nat.card G = els.length := by
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · exact (Subgroup.closure_le G).2 fun π hπ => (hmem π).1 hπ
  · exact fun π hπ => Subgroup.subset_closure ((hmem π).2 hπ)
  · have hset : (G : Set (Perm (Fin n))) = ↑els.toFinset := by
      ext π
      simp [hmem]
    have hc : Nat.card G = Nat.card (els.toFinset : Set (Perm (Fin n))) := by
      rw [← hset]
      rfl
    rw [hc, Nat.card_coe_set_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]

/-- Landau with the bound capped at `cap` (WP-2b: the bound `b = |⟨g_η⟩|` read from an oracle answer
is capped at `r!`, which it does not exceed on valid inputs). -/
def landauCap (prog : LandauLabProg) (cap : ℕ) (g : ℤ[X]) (a : List (ℚ × ℚ)) (b : ℕ) :
    GProg (Option (List (Perm (Fin g.natDegree)))) :=
  prog g a (min b cap)

theorem run_landauCap_of_le (prog : LandauLabProg) {cap b : ℕ} (h : b ≤ cap) (g : ℤ[X])
    (a : List (ℚ × ℚ)) : landauCap prog cap g a b = prog g a b := by
  unfold landauCap
  rw [min_eq_left h]

/-- The capped call costs a polynomial in the cap, whatever the requested bound. -/
theorem cost_landauCap_le {prog : LandauLabProg} (hL : IsLandauLabSepAlg prog) {O : GOracle}
    (hO : Level0Spec O) (hS : AnsSizeBound O) : ∃ K : ℕ, ∀ cap g a b,
      (landauCap prog cap g a b).cost O ≤ K * (cap + inSize g a + 2) ^ K := by
  obtain ⟨K, -, hK⟩ := (hL O hO).2 hS
  refine ⟨K, fun cap g a b => (hK g a (min b cap)).trans ?_⟩
  gcongr
  exact min_le_right _ _

/-! ### WP-1 contracts as predicates on programs -/

/-- `StabOrbitsSpec` for the program `prog` (Lemma 2.3). -/
def IsStabOrbitsAlg (prog : (f : ℤ[X]) → List (ℚ × ℚ) → ℕ → GProg (List (List ℕ))) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (∀ f a ℓ t, GoodInput f a ℓ → t ≤ f.natDegree →
      let out := (prog f a t).run O
      (∀ B ∈ out, ∀ x ∈ B, t ≤ x ∧ x < f.natDegree) ∧
      (∀ i : Fin f.natDegree, t ≤ (i : ℕ) → ∃ B ∈ out, (i : ℕ) ∈ B) ∧
      ∀ i j : Fin f.natDegree, t ≤ (i : ℕ) → t ≤ (j : ℕ) →
        ((∃ B ∈ out, (i : ℕ) ∈ B ∧ (j : ℕ) ∈ B) ↔
          ∃ π ∈ GalLab f ℓ, (∀ k : Fin f.natDegree, (k : ℕ) < t → π k = k) ∧ π i = j)) ∧
    (AnsSizeBound O →
      ∀ t : ℕ, ∃ K : ℕ, ∀ f a, (prog f a t).cost O ≤ K * (f.natDegree ^ t + inSize f a + 2) ^ K)

theorem stabOrbitsSpec_of {prog : (f : ℤ[X]) → List (ℚ × ℚ) → ℕ → GProg (List (List ℕ))}
    (h : IsStabOrbitsAlg prog) (hS : SizeHyp) : StabOrbitsSpec :=
  ⟨prog, fun O hO => ⟨(h O hO).1, (h O hO).2 (hS O hO)⟩⟩

/-- `ResolventOrbitsSpec` for the program `prog` (Lemma 2.5, subsets). -/
def IsResolventOrbitsAlg
    (prog : (f : ℤ[X]) → List (ℚ × ℚ) → ℕ → GProg (List (List (Finset (Fin f.natDegree))))) :
    Prop :=
  ∀ O : GOracle, Level0Spec O →
    (∀ f a ℓ t, GoodInput f a ℓ →
      let out := (prog f a t).run O
      (∀ B ∈ out, ∀ S ∈ B, S.card = t) ∧
      (∀ S : Finset (Fin f.natDegree), S.card = t → ∃ B ∈ out, S ∈ B) ∧
      ∀ S T : Finset (Fin f.natDegree), S.card = t → T.card = t →
        ((∃ B ∈ out, S ∈ B ∧ T ∈ B) ↔ ∃ π ∈ GalLab f ℓ, S.map π.toEmbedding = T)) ∧
    (AnsSizeBound O →
      ∀ t : ℕ, ∃ K : ℕ, ∀ f a, (prog f a t).cost O ≤ K * (f.natDegree ^ t + inSize f a + 2) ^ K)

theorem resolventOrbitsSpec_of
    {prog : (f : ℤ[X]) → List (ℚ × ℚ) → ℕ → GProg (List (List (Finset (Fin f.natDegree))))}
    (h : IsResolventOrbitsAlg prog) (hS : SizeHyp) : ResolventOrbitsSpec :=
  ⟨prog, fun O hO => ⟨(h O hO).1, (h O hO).2 (hS O hO)⟩⟩

/-- Programs computing orbits on injective `t`-tuples. -/
abbrev TupleOrbitsProg : Type :=
  (f : ℤ[X]) → List (ℚ × ℚ) → (t : ℕ) → GProg (List (List (Fin t ↪ Fin f.natDegree)))

/-- `ResolventTupleOrbitsSpec` for the program `prog` (Lemma 2.5, ordered tuples). -/
def IsResolventTupleOrbitsAlg (prog : TupleOrbitsProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (∀ f a ℓ t, GoodInput f a ℓ →
      let out := (prog f a t).run O
      (∀ x : Fin t ↪ Fin f.natDegree, ∃ B ∈ out, x ∈ B) ∧
      ∀ x y : Fin t ↪ Fin f.natDegree,
        ((∃ B ∈ out, x ∈ B ∧ y ∈ B) ↔ ∃ π ∈ GalLab f ℓ, x.trans π.toEmbedding = y)) ∧
    (AnsSizeBound O →
      ∀ t : ℕ, ∃ K : ℕ, ∀ f a, (prog f a t).cost O ≤ K * (f.natDegree ^ t + inSize f a + 2) ^ K)

theorem resolventTupleOrbitsSpec_of {prog : TupleOrbitsProg} (h : IsResolventTupleOrbitsAlg prog)
    (hS : SizeHyp) : ResolventTupleOrbitsSpec :=
  ⟨prog, fun O hO => ⟨(h O hO).1, (h O hO).2 (hS O hO)⟩⟩

/-- `GiantTestSpec` for the program `prog` (Theorem 2.4). -/
def IsGiantTestAlg (prog : (f : ℤ[X]) → List (ℚ × ℚ) → GProg (Bool × Bool)) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (SixTransitiveGiant → ∀ f a ℓ, GoodInput f a ℓ → 8 ≤ f.natDegree →
      (((prog f a).run O).1 = true ↔ IsGiant (GalLab f ℓ)) ∧
      (((prog f a).run O).2 = true ↔ GalLab f ℓ = ⊤)) ∧
    (AnsSizeBound O → ∃ K : ℕ, ∀ f a, (prog f a).cost O ≤ K * (f.natDegree + inSize f a + 2) ^ K)

theorem giantTestSpec_of {prog : (f : ℤ[X]) → List (ℚ × ℚ) → GProg (Bool × Bool)}
    (h : IsGiantTestAlg prog) (hS : SizeHyp) : GiantTestSpec :=
  ⟨prog, fun O hO => ⟨(h O hO).1, (h O hO).2 (hS O hO)⟩⟩

/-- `GiantTestRelSpec` for the program `prog` (Theorem 2.4, relative form). -/
def IsGiantTestRelAlg (prog : NFData → NFPoly → GProg Bool) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (SixTransitiveGiant → ∀ (K : NFData) (g : NFPoly) (m : ℕ)
        (e : Fin m ≃ (g.toK K).rootSet ℂ), K.Valid → (g.toK K).Monic → Irreducible (g.toK K) →
        8 ≤ m → ((prog K g).run O = true ↔ IsGiant (galPermGroup (g.toK K) ℂ e))) ∧
    (AnsSizeBound O → ∃ C : ℕ, ∀ K g, (prog K g).cost O ≤
      C * ((g.length) ^ 6 * K.μ.natDegree + K.size + g.size + 2) ^ C)

theorem giantTestRelSpec_of {prog : NFData → NFPoly → GProg Bool} (h : IsGiantTestRelAlg prog)
    (hS : SizeHyp) : GiantTestRelSpec :=
  ⟨prog, fun O hO => ⟨(h O hO).1, (h O hO).2 (hS O hO)⟩⟩

/-- `SymPolySpec` for the program `prog` (expressions as expanded polynomials). -/
def IsSymPolyAlg
    (prog : (f : ℤ[X]) → List (ℚ × ℚ) → List (MvPolynomial (Fin f.natDegree) ℤ) → GProg ℤ[X]) :
    Prop :=
  ∀ O : GOracle, Level0Spec O →
    (∀ f a ℓ (E : List (MvPolynomial (Fin f.natDegree) ℤ)), GoodInput f a ℓ →
      (∀ π ∈ GalLab f ℓ, (E.map fun Ej => exprVal ℓ (MvPolynomial.rename π Ej) : Multiset ℂ) =
        (E.map (exprVal ℓ) : Multiset ℂ)) →
      ((prog f a E).run O).map (Int.castRingHom ℂ) = (E.map fun Ej => X - C (exprVal ℓ Ej)).prod) ∧
    (AnsSizeBound O → ∃ K : ℕ, ∀ f a E, (prog f a E).cost O ≤
      K * (f.natDegree + inSize f a + (E.map mvSize).sum + 2) ^ K)

theorem symPolySpec_of
    {prog : (f : ℤ[X]) → List (ℚ × ℚ) → List (MvPolynomial (Fin f.natDegree) ℤ) → GProg ℤ[X]}
    (h : IsSymPolyAlg prog) (hS : SizeHyp) : SymPolySpec :=
  ⟨prog, fun O hO => ⟨(h O hO).1, (h O hO).2 (hS O hO)⟩⟩

/-- `MatchLabelSpec` for the program `prog`. -/
def IsMatchLabelAlg
    (prog : (f : ℤ[X]) → List (ℚ × ℚ) → (ℚ × ℚ) → GProg (Option (Fin f.natDegree))) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (∀ f a ℓ z, GoodInput f a ℓ → ∀ i : Fin f.natDegree,
      (∀ j, j ≠ i → 3 * ‖toC z - ℓ i‖ < ‖(ℓ i : ℂ) - ℓ j‖) → (prog f a z).run O = some i) ∧
    (AnsSizeBound O →
      ∃ K : ℕ, ∀ f a z, (prog f a z).cost O ≤ K * (f.natDegree + inSize f a + approxSize z + 2) ^ K)

theorem matchLabelSpec_of
    {prog : (f : ℤ[X]) → List (ℚ × ℚ) → (ℚ × ℚ) → GProg (Option (Fin f.natDegree))}
    (h : IsMatchLabelAlg prog) (hS : SizeHyp) : MatchLabelSpec :=
  ⟨prog, fun O hO => ⟨(h O hO).1, (h O hO).2 (hS O hO)⟩⟩

/-- `LandauLabSpec` for the program `prog` (Theorem 2.1 with B.12). -/
def IsLandauLabAlg (prog : LandauLabProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (∀ f a ℓ b, GoodInput f a ℓ → 1 ≤ b →
      (Nat.card (GalLab f ℓ) ≤ b →
        ∃ gens, (prog f a b).run O = some gens ∧ genGroup gens = GalLab f ℓ) ∧
      (b < Nat.card (GalLab f ℓ) → (prog f a b).run O = none)) ∧
    (AnsSizeBound O → ∃ K : ℕ, ∀ f a b, (prog f a b).cost O ≤ K * (b + inSize f a + 2) ^ K)

theorem landauLabSpec_of {prog : LandauLabProg} (h : IsLandauLabAlg prog) (hS : SizeHyp) :
    LandauLabSpec :=
  ⟨prog, fun O hO => ⟨(h O hO).1, (h O hO).2 (hS O hO)⟩⟩

/-- `LandauLabRelSpec` for the program `prog`. -/
def IsLandauLabRelAlg
    (prog : NFData → NFPoly → (a : List (ℚ × ℚ)) → ℕ → GProg (Option (List (Perm (Fin a.length))))) :
    Prop :=
  ∀ O : GOracle, Level0Spec O →
    (∀ (K : NFData) (g : NFPoly) (a : List (ℚ × ℚ)) (b : ℕ)
        (e : Fin a.length ≃ (g.toK K).rootSet ℂ), K.Valid → (g.toK K).Separable →
        LabelledBy (g.toK K) a e → 1 ≤ b →
      (Nat.card (g.toK K).Gal ≤ b →
        ∃ gens, (prog K g a b).run O = some gens ∧ genGroup gens = galPermGroup (g.toK K) ℂ e) ∧
      (b < Nat.card (g.toK K).Gal → (prog K g a b).run O = none)) ∧
    (AnsSizeBound O → ∃ C : ℕ, ∀ K g a b, (prog K g a b).cost O ≤
      C * (b + K.size + g.size + approxListSize a + 2) ^ C)

theorem landauLabRelSpec_of
    {prog : NFData → NFPoly → (a : List (ℚ × ℚ)) → ℕ → GProg (Option (List (Perm (Fin a.length))))}
    (h : IsLandauLabRelAlg prog) (hS : SizeHyp) : LandauLabRelSpec :=
  ⟨prog, fun O hO => ⟨(h O hO).1, (h O hO).2 (hS O hO)⟩⟩

/-- `PrimitivityTestSpec` for the program `prog` (Theorem 2.2 with B.13). -/
def IsPrimitivityTestAlg (prog : ℤ[X] → GProg Bool) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (∀ f : ℤ[X], f.Monic → Irreducible f → ((prog f).run O = true ↔ IsPrimitiveGal f)) ∧
    (AnsSizeBound O → ∃ K : ℕ, ∀ f, (prog f).cost O ≤ K * (polySize f + 2) ^ K)

theorem primitivityTestSpec_of {prog : ℤ[X] → GProg Bool} (h : IsPrimitivityTestAlg prog)
    (hS : SizeHyp) : PrimitivityTestSpec :=
  ⟨prog, fun O hO => ⟨(h O hO).1, (h O hO).2 (hS O hO)⟩⟩

/-! ### Branches of Theorems A, A3, A4 -/

/-- Programs for a branch of Theorem A: generators of `G` on the labels of `a`, or `none`. -/
abbrev BranchProg : Type :=
  (f : ℤ[X]) → List (ℚ × ℚ) → GProg (Option (List (Perm (Fin f.natDegree))))

/-- `CameronBranchSpec` for the program `prog` (Algorithm 3.7, Theorem 3.8). -/
def IsCameronBranchAlg (prog : BranchProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (Literature → AutAlternating → ∀ f a ℓ, GoodInput f a ℓ → IsPrimitiveGal f →
      (∀ gens, (prog f a).run O = some gens → genGroup gens = GalLab f ℓ) ∧
      ∀ m k r, IsCameron (GalLab f ℓ) m k r → 5 ≤ m →
        ∃ gens, (prog f a).run O = some gens) ∧
    (AnsSizeBound O → ∃ K : ℕ,
      (Literature → AutAlternating → ∀ f a ℓ m k r, GoodInput f a ℓ → IsPrimitiveGal f →
        IsCameron (GalLab f ℓ) m k r → 5 ≤ m →
        (prog f a).cost O ≤ K * (inSize f a + 2 ^ r * r.factorial + 2) ^ K) ∧
      ∀ f a, (prog f a).cost O ≤
        K * (inSize f a + 2) ^ (K * (Nat.log 2 (Nat.log 2 f.natDegree) + 1)))

theorem cameronBranchSpec_of {prog : BranchProg} (h : IsCameronBranchAlg prog) (hS : SizeHyp) :
    CameronBranchSpec :=
  ⟨prog, fun O hO => ⟨(h O hO).1, (h O hO).2 (hS O hO)⟩⟩

/-- `A3BranchSpec` for the program `prog` (Theorem A3). -/
def IsA3BranchAlg (prog : BranchProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (Literature → ∀ f a ℓ, GoodInput f a ℓ →
      (IsKTransitiveGal f 3 → ∃ gens, (prog f a).run O = some gens ∧ genGroup gens = GalLab f ℓ) ∧
      (¬ IsKTransitiveGal f 3 → (prog f a).run O = none)) ∧
    (AnsSizeBound O → ∃ K : ℕ, ∀ f a, (prog f a).cost O ≤ K * (inSize f a + 2) ^ K)

theorem a3BranchSpec_of {prog : BranchProg} (h : IsA3BranchAlg prog) (hS : SizeHyp) :
    A3BranchSpec :=
  ⟨prog, fun O hO => ⟨(h O hO).1, (h O hO).2 (hS O hO)⟩⟩

/-- Programs for the recognition step of Theorem A4. -/
abbrev RecognitionProg : Type :=
  (f : ℤ[X]) → List (ℚ × ℚ) →
    GProg (Option (List (Perm (Fin f.natDegree)) × List (Perm (Fin f.natDegree))))

/-- `RecognitionSpec'` for the program `prog` (Propositions 4.5 and 4.8). -/
def IsRecognitionAlg (prog : RecognitionProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (Literature → ∀ f a ℓ, GoodInput f a ℓ →
      (Prop45Hyp f ℓ → ∃ out, (prog f a).run O = some out) ∧
      ∀ S A, (prog f a).run O = some (S, A) → Prop45Hyp f ℓ →
        genGroup S ≤ GalLab f ℓ ∧ ((genGroup S).subgroupOf (GalLab f ℓ)).Normal ∧
        GalLab f ℓ ≤ genGroup A ∧ ((genGroup S).subgroupOf (genGroup A)).Normal ∧
        (∃ k, Subgroup.derivedSeries (genGroup A) k ≤ (genGroup S).subgroupOf (genGroup A)) ∧
        ((genGroup S).subgroupOf (genGroup A)).index ≤ f.natDegree) ∧
    (AnsSizeBound O → ∃ K : ℕ, ∀ f a, (prog f a).cost O ≤ K * (inSize f a + 2) ^ K)

theorem recognitionSpec'_of {prog : RecognitionProg} (h : IsRecognitionAlg prog) (hS : SizeHyp) :
    RecognitionSpec' :=
  ⟨prog, fun O hO => ⟨(h O hO).1, (h O hO).2 (hS O hO)⟩⟩

/-- Programs for the twisted branch of Theorem A4. -/
abbrev OuterProg : Type := (f : ℤ[X]) → List (ℚ × ℚ) → GProg (Option (OuterOut f.natDegree))

/-- The clauses of `OuterSpec` for one program. -/
def OuterClauses (δ : ℝ) (prog : OuterProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (QRH δ → AnalyticLiterature → Literature → ∀ f a ℓ, GoodInput f a ℓ → Prop45Hyp f ℓ →
      ∃ out, (prog f a).run O = some out ∧
        ∀ ℓ' : Labelling f, out.LabelsOK ℓ' → genGroup out.gens = GalLab f ℓ') ∧
    (AnsSizeBound O → ∃ K : ℕ, ∀ f a, (prog f a).cost O ≤ K * (inSize f a + 2) ^ K)

/-- `OuterSpec` for the family `prog c` of programs (Proposition 4.9): for every `δ`, some
constant `c` (a cutoff of the prime search, which depends on the Chebotarev constant) makes
`prog c` meet the clauses. -/
def IsOuterAlg (prog : ℕ → OuterProg) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∃ c : ℕ, OuterClauses δ (prog c)

theorem outerSpec_of {prog : ℕ → OuterProg} (h : IsOuterAlg prog) (hS : SizeHyp) : OuterSpec := by
  intro δ hδ hδ'
  obtain ⟨c, hc⟩ := h δ hδ hδ'
  exact ⟨prog c, fun O hO => ⟨(hc O hO).1, (hc O hO).2 (hS O hO)⟩⟩

/-! ### WP-8: Theorem B (b) -/

/-- `ThmBSpec` for the program `prog`. -/
def IsThmBAlg (prog : (g : ℤ[X]) → List (ℚ × ℚ) → ℚ[X] → GProg ℕ) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (∀ g a ℓ d, GoodInput g a ℓ → ∀ hm : 3 ≤ g.natDegree, alternatingGroup _ ≤ GalLab g ℓ →
      let δ := aeval (ℓ ⟨0, by omega⟩ : ℂ) d
      δ ≠ 0 → (¬ ∃ y ∈ IntermediateField.adjoin ℚ {(ℓ ⟨0, by omega⟩ : ℂ)}, y ^ 2 = δ) →
      δ ∉ Set.range (algebraMap ℚ ℂ) →
      ((prog g a d).run O = 0 ↔ relModule ℓ d = {0}) ∧
      ((prog g a d).run O = 1 ↔ relModule ℓ d = {0, 1}) ∧
      ((prog g a d).run O = 2 ↔ relModule ℓ d = {v | ∑ i, v i = 0}) ∧
      ((prog g a d).run O = 3 ↔ relModule ℓ d = Set.univ)) ∧
    (AnsSizeBound O → ∃ K : ℕ, ∀ g a d, (prog g a d).cost O ≤ K * (inSize g a + qpolySize d + 2) ^ K)

theorem thmBSpec_of {prog : (g : ℤ[X]) → List (ℚ × ℚ) → ℚ[X] → GProg ℕ} (h : IsThmBAlg prog)
    (hS : SizeHyp) : ThmBSpec :=
  ⟨prog, fun O hO => ⟨(h O hO).1, (h O hO).2 (hS O hO)⟩⟩

end

end GaloisGroups.E2E
