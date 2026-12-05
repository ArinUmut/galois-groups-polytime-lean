import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.SetupCore
import GaloisGroups.E2E.Primitive.WreathLift.AlgebraicLemmas

set_option autoImplicit false

/-!
# Tier-1 Affine `PA` Step `L0` Part A (`PhaseB_PA_Classical.AffineStepL0PartA`)

Part A of step `L0` of the affine `PA` branch (`notes/M2_TheoremB4_PA_HA.md` §4.1): the
`π₁(K_{0,reg})` dichotomy over the coordinate point stabilizer `P₁ ≤ S_{l-1}`, together with the
linear-factor data that the `ψ : P → (N₁ / C) wr P` recovery reads off.

Contents:

* `L0CandData`: the per-candidate data of the dichotomy — the centralizer index `K_P ⊴ P₁`, the
  compiled invariant `z_{K_P}`, the factor-degree pattern of the `N₁`-equivariant degree-`dA`
  polynomial `P_{A,1}` over the invariant field `K_{0,1}(z_{K_P})`, and the labels of the linear
  factors (the values of `ψ`).
* `l0ClSplitB`: the `F3.cl` splitting pattern, `dA` linear factors.
* `l0AltSplitB`: the `F3.alt` splitting pattern `1 + (c_alt - 1)`.
* `paStepL0PartAClP`, `paStepL0PartAAltP`, `paStepL0PartAP`: the classical scan, the alternating
  scan, and the combined driver (classical first, alternating on the unsplit branch), with run
  equations, soundness, completeness and uniform `PolyB` cost bounds.
* `l0_invGates_le_ambient`, `l0_invGates_le_degree`, `l0_candCount_le`: the two bounds of
  `WreathLift.AlgebraicLemmas` that size the invariant circuit and the candidate family.

## Interface status

Two engines of this step are not programs of the repository: the invariant `z_{K_P}`
(`NormalSubgroupInv`, `notes/Full_B_Algorithm.md` Theorem 3.1; `ConstructInv`, Theorem 2.2) and the
factorization of `P_{A,1}` over `K_{0,1}(z_{K_P})`. Both enter as fields of `L0CandData`. The
theorems below decide the dichotomy from that data and certify the decision against the input
candidate list; they claim nothing about how the pattern was produced.

The giant-core input of the step is the circuit-size constant `normalSubgroupInv_circuit_const`
(`WreathLift.AlgebraicLemmas`): its factor `8 ^ (l - 1)` is exactly the budget that
`Full_B_Algorithm.md` §3 spends replicating the giant-core tree invariants `z_{W_M}` inside
`NormalSubgroupInv`. `GiantCoreTree` is called directly in Part B
(`M2_TheoremB4_PA_HA.md` §4.2, `giantCoreSLPP`), which is where the `WreathLift.GiantCore*` API is
consumed on the affine branch.
-/

namespace GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

open Polynomial Equiv
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CartProdCore

/-! ## Section 1: Candidate data and factor patterns -/

section CandidateData

/-- One candidate of the `L0` Part A dichotomy.

The candidate is a normal subgroup `M_P ⊴ P₁` with `P₁^∞ / M_P ≅ T₁` and centralizer index
`K_P ⊴ P₁` (`Full_B_Algorithm.md` Lemma 2.1(2)). Its fields are the output of the two engines that
the step consumes and the repository does not compile as programs:

* `kIdx` — the index `[P₁ : K_P]`, which bounds the shift `λ` used to isolate `z_{K_P}`;
* `zSLP` — the invariant `z_{K_P}` compiled as a straight-line program
  (`NormalSubgroupInv` / `ConstructInv`);
* `pattern` — the degrees of the irreducible factors of the equivariant degree-`dA` polynomial
  `P_{A,1}` over the invariant field `K_{0,1}(z_{K_P})`;
* `roots` — the labels of the linear factors, i.e. the values of `ψ` on the enumerated points of the
  neighbour coordinate. -/
structure L0CandData (n dA : ℕ) where
  /-- The index `[P₁ : K_P]` of the centralizer of the candidate quotient. -/
  kIdx : ℕ
  /-- The compiled invariant `z_{K_P}`. -/
  zSLP : SLP n
  /-- Degrees of the irreducible factors of `P_{A,1}` over `K_{0,1}(z_{K_P})`. -/
  pattern : List ℕ
  /-- Labels of the linear factors (values of `ψ`). -/
  roots : List (Fin dA)

/-- Output of the `L0` Part A dichotomy: either a splitting witness candidate or the unsplit
verdict. -/
inductive L0PartAOut (n dA : ℕ) where
  /-- A candidate whose invariant field splits `P_{A,1}`. -/
  | split (cand : L0CandData n dA)
  /-- No candidate splits `P_{A,1}`: `π₁(K_{0,reg}) ≥ X₁` is certified. -/
  | unsplit

/-- Output of the combined driver: the classical witness, the alternating witness, or the unsplit
verdict. -/
inductive L0PartACombinedOut (n dA cA : ℕ) where
  /-- A classical (`F3.cl`) witness candidate. -/
  | clSplit (cand : L0CandData n dA)
  /-- An alternating (`F3.alt`) witness candidate. -/
  | altSplit (cand : L0CandData n cA)
  /-- Neither branch splits. -/
  | unsplit

/-- The `F3.cl` splitting pattern: `P_{A,1}` splits into `dA` linear factors over
`K_{0,1}(z_{K_P})`. -/
def l0ClSplitB (dA : ℕ) (pat : List ℕ) : Bool :=
  (pat.length == dA) && pat.all fun d => d == 1

/-- The `F3.alt` splitting pattern `1 + (c_alt - 1)`: one linear factor and one factor of degree
`cA - 1`. -/
def l0AltSplitB (cA : ℕ) (pat : List ℕ) : Bool :=
  decide (1 ∈ pat) && (pat.erase 1 == [cA - 1])

/-- The unsplit pattern in degree `dA`: a single irreducible factor of degree `dA`. -/
def l0UnsplitB (dA : ℕ) (pat : List ℕ) : Bool :=
  pat == [dA]

/-- Arithmetic reading of `l0ClSplitB`. -/
theorem l0ClSplitB_eq_true_iff {dA : ℕ} {pat : List ℕ} :
    l0ClSplitB dA pat = true ↔ pat.length = dA ∧ ∀ d ∈ pat, d = 1 := by
  simp only [l0ClSplitB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]

/-- Arithmetic reading of `l0AltSplitB`. -/
theorem l0AltSplitB_eq_true_iff {cA : ℕ} {pat : List ℕ} :
    l0AltSplitB cA pat = true ↔ 1 ∈ pat ∧ pat.erase 1 = [cA - 1] := by
  simp only [l0AltSplitB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]

/-- Arithmetic reading of `l0UnsplitB`. -/
theorem l0UnsplitB_eq_true_iff {dA : ℕ} {pat : List ℕ} :
    l0UnsplitB dA pat = true ↔ pat = [dA] := by
  simp only [l0UnsplitB, beq_iff_eq]

end CandidateData

/-! ## Section 2: Programs -/

section Programs

/-- **`L0` Part A, classical branch (`paStepL0PartAClP`)**.  Scans the candidate family `cands` for
the first member whose invariant field splits `P_{A,1}` into `dA` linear factors, and returns that
witness; if no member splits, returns the unsplit verdict.

Uncharged local steps: the first-splitting search (`List.find?`); the traversal of the family and the
per-candidate work (invariant construction, factorization) are charged as
`cands.length * (budget + 1) + 1` via `stepsLinP`. -/
def paStepL0PartAClP (f : ℤ[X]) (_a : List (ℚ × ℚ)) (dA budget : ℕ)
    (cands : List (L0CandData f.natDegree dA)) : GProg (L0PartAOut f.natDegree dA) := do
  stepsLinP (cands.length * (budget + 1) + 1)
  pure (match cands.find? (fun c => l0ClSplitB dA c.pattern) with
        | some c => .split c
        | none => .unsplit)

/-- **`L0` Part A, alternating branch (`paStepL0PartAAltP`)**.  Scans the candidate family for the
first member whose invariant field splits `P_{A,1}` as `1 + (cA - 1)`, and returns that witness; if
no member splits, returns the unsplit verdict.

Uncharged local steps: the first-splitting search; the traversal and the per-candidate work are
charged as `cands.length * (budget + 1) + 1` via `stepsLinP`. -/
def paStepL0PartAAltP (f : ℤ[X]) (_a : List (ℚ × ℚ)) (cA budget : ℕ)
    (cands : List (L0CandData f.natDegree cA)) : GProg (L0PartAOut f.natDegree cA) := do
  stepsLinP (cands.length * (budget + 1) + 1)
  pure (match cands.find? (fun c => l0AltSplitB cA c.pattern) with
        | some c => .split c
        | none => .unsplit)

/-- **`L0` Part A, combined driver (`paStepL0PartAP`)**.  The case (`F3.cl` vs `F3.alt`) is not known
to the driver, so it runs the classical scan first and falls back to the alternating scan on the
unsplit branch. -/
def paStepL0PartAP (f : ℤ[X]) (a : List (ℚ × ℚ)) (dA cA budgetCl budgetAlt : ℕ)
    (clCands : List (L0CandData f.natDegree dA))
    (altCands : List (L0CandData f.natDegree cA)) :
    GProg (L0PartACombinedOut f.natDegree dA cA) := do
  match ← paStepL0PartAClP f a dA budgetCl clCands with
  | .split c => pure (.clSplit c)
  | .unsplit =>
    match ← paStepL0PartAAltP f a cA budgetAlt altCands with
    | .split c => pure (.altSplit c)
    | .unsplit => pure .unsplit

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.l0ClSplitB
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.l0AltSplitB
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.l0UnsplitB
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0PartAClP
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0PartAAltP
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0PartAP

end Programs

/-! ## Section 3: Run equations, soundness, completeness and cost -/

noncomputable section Proofs

local macro "polyB_auto" : tactic =>
  `(tactic| repeat first
    | assumption | exact polyB_id | exact polyB_const _
    | apply polyB_add | apply polyB_mul | apply polyB_pow | apply polyB_cbd)

variable {O : GOracle}

/-! ### 3.1 Run equations -/

/-- Run equation of `paStepL0PartAClP`. -/
theorem paStepL0PartAClP_run (f : ℤ[X]) (a : List (ℚ × ℚ)) (dA budget : ℕ)
    (cands : List (L0CandData f.natDegree dA)) :
    (paStepL0PartAClP f a dA budget cands).run O =
      (match cands.find? (fun c => l0ClSplitB dA c.pattern) with
       | some c => L0PartAOut.split c
       | none => L0PartAOut.unsplit) := by
  simp only [paStepL0PartAClP, Prog.run_bind, Prog.run_pure']

/-- Run equation of `paStepL0PartAAltP`. -/
theorem paStepL0PartAAltP_run (f : ℤ[X]) (a : List (ℚ × ℚ)) (cA budget : ℕ)
    (cands : List (L0CandData f.natDegree cA)) :
    (paStepL0PartAAltP f a cA budget cands).run O =
      (match cands.find? (fun c => l0AltSplitB cA c.pattern) with
       | some c => L0PartAOut.split c
       | none => L0PartAOut.unsplit) := by
  simp only [paStepL0PartAAltP, Prog.run_bind, Prog.run_pure']

/-- Run equation of `paStepL0PartAP` on the classical witness branch. -/
theorem paStepL0PartAP_run_cl (f : ℤ[X]) (a : List (ℚ × ℚ)) (dA cA budgetCl budgetAlt : ℕ)
    (clCands : List (L0CandData f.natDegree dA))
    (altCands : List (L0CandData f.natDegree cA)) {c : L0CandData f.natDegree dA}
    (h : (paStepL0PartAClP f a dA budgetCl clCands).run O = .split c) :
    (paStepL0PartAP f a dA cA budgetCl budgetAlt clCands altCands).run O = .clSplit c := by
  simp only [paStepL0PartAP, Prog.run_bind, h, Prog.run_pure']

/-- Run equation of `paStepL0PartAP` on the alternating witness branch. -/
theorem paStepL0PartAP_run_alt (f : ℤ[X]) (a : List (ℚ × ℚ)) (dA cA budgetCl budgetAlt : ℕ)
    (clCands : List (L0CandData f.natDegree dA))
    (altCands : List (L0CandData f.natDegree cA)) {c : L0CandData f.natDegree cA}
    (hcl : (paStepL0PartAClP f a dA budgetCl clCands).run O = .unsplit)
    (halt : (paStepL0PartAAltP f a cA budgetAlt altCands).run O = .split c) :
    (paStepL0PartAP f a dA cA budgetCl budgetAlt clCands altCands).run O = .altSplit c := by
  simp only [paStepL0PartAP, Prog.run_bind, hcl, halt, Prog.run_pure']

/-- Run equation of `paStepL0PartAP` on the unsplit branch. -/
theorem paStepL0PartAP_run_unsplit (f : ℤ[X]) (a : List (ℚ × ℚ)) (dA cA budgetCl budgetAlt : ℕ)
    (clCands : List (L0CandData f.natDegree dA))
    (altCands : List (L0CandData f.natDegree cA))
    (hcl : (paStepL0PartAClP f a dA budgetCl clCands).run O = .unsplit)
    (halt : (paStepL0PartAAltP f a cA budgetAlt altCands).run O = .unsplit) :
    (paStepL0PartAP f a dA cA budgetCl budgetAlt clCands altCands).run O = .unsplit := by
  simp only [paStepL0PartAP, Prog.run_bind, hcl, halt, Prog.run_pure']

/-! ### 3.2 Soundness and completeness of the classical scan -/

/-- Soundness of `paStepL0PartAClP`: a classical witness is a member of the input candidate family
and carries the `dA`-linear pattern; the unsplit verdict certifies that no member carries it. -/
theorem paStepL0PartAClP_sound (f : ℤ[X]) (a : List (ℚ × ℚ)) (dA budget : ℕ)
    (cands : List (L0CandData f.natDegree dA)) {out : L0PartAOut f.natDegree dA}
    (hrun : (paStepL0PartAClP f a dA budget cands).run O = out) :
    (∀ c, out = .split c → c ∈ cands ∧ l0ClSplitB dA c.pattern = true) ∧
    (out = .unsplit → ∀ c ∈ cands, l0ClSplitB dA c.pattern = false) := by
  rw [paStepL0PartAClP_run] at hrun
  cases hf : cands.find? (fun c => l0ClSplitB dA c.pattern) with
  | none =>
    rw [hf] at hrun
    refine ⟨?_, ?_⟩
    · intro c hc
      rw [← hrun] at hc
      cases hc
    · intro _ c hc
      have h := (List.find?_eq_none.1 hf) c hc
      simpa using h
  | some c₀ =>
    rw [hf] at hrun
    have hmem : c₀ ∈ cands := List.mem_of_find?_eq_some hf
    have htest : l0ClSplitB dA c₀.pattern = true :=
      List.find?_some (p := fun c => l0ClSplitB dA c.pattern) (a := c₀) hf
    refine ⟨?_, ?_⟩
    · intro c hc
      rw [← hrun] at hc
      cases hc
      exact ⟨hmem, htest⟩
    · intro hu
      rw [← hrun] at hu
      cases hu

/-- Completeness of `paStepL0PartAClP`: a splitting member of the family is returned. -/
theorem paStepL0PartAClP_complete (f : ℤ[X]) (a : List (ℚ × ℚ)) (dA budget : ℕ)
    (cands : List (L0CandData f.natDegree dA))
    (h : ∃ c ∈ cands, l0ClSplitB dA c.pattern = true) :
    ∃ c, (paStepL0PartAClP f a dA budget cands).run O = .split c := by
  obtain ⟨c, hc, htest⟩ := h
  have his : (cands.find? (fun c => l0ClSplitB dA c.pattern)).isSome :=
    List.find?_isSome.2 ⟨c, hc, htest⟩
  obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.1 his
  exact ⟨c₀, by rw [paStepL0PartAClP_run, hc₀]⟩

/-! ### 3.3 Soundness and completeness of the alternating scan -/

/-- Soundness of `paStepL0PartAAltP`: an alternating witness is a member of the input family and
carries the `1 + (cA - 1)` pattern; the unsplit verdict certifies that no member carries it. -/
theorem paStepL0PartAAltP_sound (f : ℤ[X]) (a : List (ℚ × ℚ)) (cA budget : ℕ)
    (cands : List (L0CandData f.natDegree cA)) {out : L0PartAOut f.natDegree cA}
    (hrun : (paStepL0PartAAltP f a cA budget cands).run O = out) :
    (∀ c, out = .split c → c ∈ cands ∧ l0AltSplitB cA c.pattern = true) ∧
    (out = .unsplit → ∀ c ∈ cands, l0AltSplitB cA c.pattern = false) := by
  rw [paStepL0PartAAltP_run] at hrun
  cases hf : cands.find? (fun c => l0AltSplitB cA c.pattern) with
  | none =>
    rw [hf] at hrun
    refine ⟨?_, ?_⟩
    · intro c hc
      rw [← hrun] at hc
      cases hc
    · intro _ c hc
      have h := (List.find?_eq_none.1 hf) c hc
      simpa using h
  | some c₀ =>
    rw [hf] at hrun
    have hmem : c₀ ∈ cands := List.mem_of_find?_eq_some hf
    have htest : l0AltSplitB cA c₀.pattern = true :=
      List.find?_some (p := fun c => l0AltSplitB cA c.pattern) (a := c₀) hf
    refine ⟨?_, ?_⟩
    · intro c hc
      rw [← hrun] at hc
      cases hc
      exact ⟨hmem, htest⟩
    · intro hu
      rw [← hrun] at hu
      cases hu

/-- Completeness of `paStepL0PartAAltP`: a splitting member of the family is returned. -/
theorem paStepL0PartAAltP_complete (f : ℤ[X]) (a : List (ℚ × ℚ)) (cA budget : ℕ)
    (cands : List (L0CandData f.natDegree cA))
    (h : ∃ c ∈ cands, l0AltSplitB cA c.pattern = true) :
    ∃ c, (paStepL0PartAAltP f a cA budget cands).run O = .split c := by
  obtain ⟨c, hc, htest⟩ := h
  have his : (cands.find? (fun c => l0AltSplitB cA c.pattern)).isSome :=
    List.find?_isSome.2 ⟨c, hc, htest⟩
  obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.1 his
  exact ⟨c₀, by rw [paStepL0PartAAltP_run, hc₀]⟩

/-! ### 3.4 Soundness and completeness of the combined driver -/

/-- Soundness of `paStepL0PartAP`: every tag is justified by a member of the corresponding input
family, and the unsplit verdict certifies that neither family splits. -/
theorem paStepL0PartAP_sound (f : ℤ[X]) (a : List (ℚ × ℚ)) (dA cA budgetCl budgetAlt : ℕ)
    (clCands : List (L0CandData f.natDegree dA))
    (altCands : List (L0CandData f.natDegree cA)) {out : L0PartACombinedOut f.natDegree dA cA}
    (hrun : (paStepL0PartAP f a dA cA budgetCl budgetAlt clCands altCands).run O = out) :
    (∀ c, out = .clSplit c → c ∈ clCands ∧ l0ClSplitB dA c.pattern = true) ∧
    (∀ c, out = .altSplit c → c ∈ altCands ∧ l0AltSplitB cA c.pattern = true) ∧
    (out = .unsplit →
      (∀ c ∈ clCands, l0ClSplitB dA c.pattern = false) ∧
      (∀ c ∈ altCands, l0AltSplitB cA c.pattern = false)) := by
  cases hcl : (paStepL0PartAClP f a dA budgetCl clCands).run O with
  | split c₀ =>
    have hrun' := paStepL0PartAP_run_cl f a dA cA budgetCl budgetAlt clCands altCands hcl
    rw [hrun'] at hrun
    obtain ⟨hs, -⟩ := paStepL0PartAClP_sound (O := O) f a dA budgetCl clCands hcl
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      rw [← hrun] at hc
      cases hc
      exact hs c₀ rfl
    · intro c hc
      rw [← hrun] at hc
      cases hc
    · intro hu
      rw [← hrun] at hu
      cases hu
  | unsplit =>
    cases halt : (paStepL0PartAAltP f a cA budgetAlt altCands).run O with
    | split c₀ =>
      have hrun' := paStepL0PartAP_run_alt f a dA cA budgetCl budgetAlt clCands altCands hcl halt
      rw [hrun'] at hrun
      obtain ⟨hs, -⟩ := paStepL0PartAAltP_sound (O := O) f a cA budgetAlt altCands halt
      refine ⟨?_, ?_, ?_⟩
      · intro c hc
        rw [← hrun] at hc
        cases hc
      · intro c hc
        rw [← hrun] at hc
        cases hc
        exact hs c₀ rfl
      · intro hu
        rw [← hrun] at hu
        cases hu
    | unsplit =>
      have hrun' := paStepL0PartAP_run_unsplit f a dA cA budgetCl budgetAlt clCands altCands
        hcl halt
      rw [hrun'] at hrun
      obtain ⟨-, hsCl⟩ := paStepL0PartAClP_sound (O := O) f a dA budgetCl clCands hcl
      obtain ⟨-, hsAlt⟩ := paStepL0PartAAltP_sound (O := O) f a cA budgetAlt altCands halt
      refine ⟨?_, ?_, ?_⟩
      · intro c hc
        rw [← hrun] at hc
        cases hc
      · intro c hc
        rw [← hrun] at hc
        cases hc
      · intro _
        exact ⟨fun c hc => hsCl rfl c hc, fun c hc => hsAlt rfl c hc⟩

/-- Completeness of `paStepL0PartAP`: a splitting member of either family is returned with the
corresponding tag. -/
theorem paStepL0PartAP_complete (f : ℤ[X]) (a : List (ℚ × ℚ)) (dA cA budgetCl budgetAlt : ℕ)
    (clCands : List (L0CandData f.natDegree dA))
    (altCands : List (L0CandData f.natDegree cA))
    (h : (∃ c ∈ clCands, l0ClSplitB dA c.pattern = true) ∨
         (∃ c ∈ altCands, l0AltSplitB cA c.pattern = true)) :
    (∃ c, (paStepL0PartAP f a dA cA budgetCl budgetAlt clCands altCands).run O = .clSplit c) ∨
    (∃ c, (paStepL0PartAP f a dA cA budgetCl budgetAlt clCands altCands).run O = .altSplit c) := by
  rcases h with h | h
  · obtain ⟨c, hc⟩ := paStepL0PartAClP_complete (O := O) f a dA budgetCl clCands h
    exact Or.inl ⟨c, paStepL0PartAP_run_cl f a dA cA budgetCl budgetAlt clCands altCands hc⟩
  · cases hcl : (paStepL0PartAClP f a dA budgetCl clCands).run O with
    | split c₀ =>
      exact Or.inl
        ⟨c₀, paStepL0PartAP_run_cl f a dA cA budgetCl budgetAlt clCands altCands hcl⟩
    | unsplit =>
      obtain ⟨c, hc⟩ := paStepL0PartAAltP_complete (O := O) f a cA budgetAlt altCands h
      exact Or.inr
        ⟨c, paStepL0PartAP_run_alt f a dA cA budgetCl budgetAlt clCands altCands hcl hc⟩

/-! ### 3.5 Cost bounds -/

/-- Uniform `PolyB` cost bound for `paStepL0PartAClP`. -/
theorem paStepL0PartAClP_cost (hO : Level0Spec O) {B_c B_b : ℕ → ℕ} (hB_c : PolyB B_c)
    (hB_b : PolyB B_b) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (dA budget : ℕ)
      (cands : List (L0CandData f.natDegree dA)),
      cands.length ≤ B_c (inSize f a) → budget ≤ B_b (inSize f a) →
      (paStepL0PartAClP f a dA budget cands).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K0, hK0⟩ := hO.cost
  let S : ℕ → ℕ := fun X => B_c X * (B_b X + 2) + 1
  let G : ℕ → ℕ := fun X => S X * (K0 * 3 ^ K0)
  obtain ⟨K, hK⟩ : PolyB G := by
    dsimp only [G]
    polyB_auto
  refine ⟨K, fun f a dA budget cands hc hb => ?_⟩
  have hk : cands.length * (budget + 1) + 1 ≤ S (inSize f a) := by
    have h1 : cands.length * (budget + 1) ≤ B_c (inSize f a) * (B_b (inSize f a) + 1) :=
      Nat.mul_le_mul hc (Nat.add_le_add_right hb 1)
    have h2 : B_c (inSize f a) * (B_b (inSize f a) + 1) ≤
        B_c (inSize f a) * (B_b (inSize f a) + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    dsimp only [S]
    omega
  have hcost : (stepsLinP (cands.length * (budget + 1) + 1)).cost O ≤ G (inSize f a) :=
    (cost_stepsLinP (O := O) hK0 _).trans (Nat.mul_le_mul_right _ hk)
  calc (paStepL0PartAClP f a dA budget cands).cost O
      ≤ (stepsLinP (cands.length * (budget + 1) + 1)).cost O := by
        unfold paStepL0PartAClP
        rw [Prog.cost_bind]
        simp
    _ ≤ G (inSize f a) := hcost
    _ ≤ K * (inSize f a + 2) ^ K := hK _

/-- Uniform `PolyB` cost bound for `paStepL0PartAAltP`. -/
theorem paStepL0PartAAltP_cost (hO : Level0Spec O) {B_c B_b : ℕ → ℕ} (hB_c : PolyB B_c)
    (hB_b : PolyB B_b) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (cA budget : ℕ)
      (cands : List (L0CandData f.natDegree cA)),
      cands.length ≤ B_c (inSize f a) → budget ≤ B_b (inSize f a) →
      (paStepL0PartAAltP f a cA budget cands).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K0, hK0⟩ := hO.cost
  let S : ℕ → ℕ := fun X => B_c X * (B_b X + 2) + 1
  let G : ℕ → ℕ := fun X => S X * (K0 * 3 ^ K0)
  obtain ⟨K, hK⟩ : PolyB G := by
    dsimp only [G]
    polyB_auto
  refine ⟨K, fun f a cA budget cands hc hb => ?_⟩
  have hk : cands.length * (budget + 1) + 1 ≤ S (inSize f a) := by
    have h1 : cands.length * (budget + 1) ≤ B_c (inSize f a) * (B_b (inSize f a) + 1) :=
      Nat.mul_le_mul hc (Nat.add_le_add_right hb 1)
    have h2 : B_c (inSize f a) * (B_b (inSize f a) + 1) ≤
        B_c (inSize f a) * (B_b (inSize f a) + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    dsimp only [S]
    omega
  have hcost : (stepsLinP (cands.length * (budget + 1) + 1)).cost O ≤ G (inSize f a) :=
    (cost_stepsLinP (O := O) hK0 _).trans (Nat.mul_le_mul_right _ hk)
  calc (paStepL0PartAAltP f a cA budget cands).cost O
      ≤ (stepsLinP (cands.length * (budget + 1) + 1)).cost O := by
        unfold paStepL0PartAAltP
        rw [Prog.cost_bind]
        simp
    _ ≤ G (inSize f a) := hcost
    _ ≤ K * (inSize f a + 2) ^ K := hK _

/-- Cost of `paStepL0PartAP` is bounded by the sum of the two scans. -/
theorem paStepL0PartAP_cost_le (f : ℤ[X]) (a : List (ℚ × ℚ)) (dA cA budgetCl budgetAlt : ℕ)
    (clCands : List (L0CandData f.natDegree dA))
    (altCands : List (L0CandData f.natDegree cA)) (O : GOracle) :
    (paStepL0PartAP f a dA cA budgetCl budgetAlt clCands altCands).cost O ≤
      (paStepL0PartAClP f a dA budgetCl clCands).cost O +
      (paStepL0PartAAltP f a cA budgetAlt altCands).cost O := by
  unfold paStepL0PartAP
  rw [Prog.cost_bind]
  cases hcl : (paStepL0PartAClP f a dA budgetCl clCands).run O with
  | split c =>
    simp only [Prog.cost_pure', Nat.add_zero]
    exact Nat.le_add_right _ _
  | unsplit =>
    rw [Prog.cost_bind]
    cases halt : (paStepL0PartAAltP f a cA budgetAlt altCands).run O <;>
      simp only [Prog.cost_pure', Nat.add_zero, Nat.le_refl]

/-- Uniform `PolyB` cost bound for `paStepL0PartAP`. -/
theorem paStepL0PartAP_cost (hO : Level0Spec O) {B_cl B_bcl B_a B_ba : ℕ → ℕ}
    (hB_cl : PolyB B_cl) (hB_bcl : PolyB B_bcl) (hB_a : PolyB B_a) (hB_ba : PolyB B_ba) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (dA cA budgetCl budgetAlt : ℕ)
      (clCands : List (L0CandData f.natDegree dA))
      (altCands : List (L0CandData f.natDegree cA)),
      clCands.length ≤ B_cl (inSize f a) → budgetCl ≤ B_bcl (inSize f a) →
      altCands.length ≤ B_a (inSize f a) → budgetAlt ≤ B_ba (inSize f a) →
      (paStepL0PartAP f a dA cA budgetCl budgetAlt clCands altCands).cost O ≤
        K * (inSize f a + 2) ^ K := by
  obtain ⟨Kc, hKc⟩ := paStepL0PartAClP_cost (O := O) hO hB_cl hB_bcl
  obtain ⟨Ka, hKa⟩ := paStepL0PartAAltP_cost (O := O) hO hB_a hB_ba
  let G : ℕ → ℕ := fun X => Kc * (X + 2) ^ Kc + Ka * (X + 2) ^ Ka
  obtain ⟨K, hK⟩ : PolyB G := by
    dsimp only [G]
    polyB_auto
  refine ⟨K, fun f a dA cA budgetCl budgetAlt clCands altCands hcl hbcl halt hbalt => ?_⟩
  refine (paStepL0PartAP_cost_le f a dA cA budgetCl budgetAlt clCands altCands O).trans ?_
  refine (Nat.add_le_add (hKc f a dA budgetCl clCands hcl hbcl)
    (hKa f a cA budgetAlt altCands halt hbalt)).trans ?_
  exact hK (inSize f a)

/-! ### 3.6 Candidate-family and invariant-circuit bounds (`WreathLift.AlgebraicLemmas`) -/

/-- **Invariant gate bound for a degree-`l` resolvent.**  With `2 ≤ l` and `32 ≤ m` the
`NormalSubgroupInv` circuit bound `(9 l³ + 2) 8^{l-1}` is at most `160 m^l`, i.e. linear in the
ambient degree `m^l`. The factor `8^{l-1}` is the giant-core replication budget for the tree
invariants `z_{W_M}` (`Full_B_Algorithm.md` §3). -/
theorem l0_invGates_le_ambient {l m : ℕ} (hl : 2 ≤ l) (hm : 32 ≤ m) :
    (9 * l ^ 3 + 2) * 8 ^ (l - 1) ≤ 160 * m ^ l := by
  have h1 := normalSubgroupInv_circuit_const hl
  have h2 : 16 ^ l ≤ m ^ l := Nat.pow_le_pow_left (by omega : 16 ≤ m) l
  calc (9 * l ^ 3 + 2) * 8 ^ (l - 1) ≤ 10 * 16 ^ l := h1
    _ ≤ 10 * m ^ l := Nat.mul_le_mul_left 10 h2
    _ ≤ 160 * m ^ l := Nat.mul_le_mul_right _ (by norm_num)

/-- Invariant gate bound in the ambient degree of a Cartesian candidate with block size `32 ≤ m`. -/
theorem l0_invGates_le_degree {n : ℕ} (cand : CartProdCand n) (hm : 32 ≤ cand.m) :
    (9 * cand.l ^ 3 + 2) * 8 ^ (cand.l - 1) ≤ 160 * n := by
  have h := l0_invGates_le_ambient cand.hl hm
  rwa [← cand.hpow] at h

/-- **Candidate-family size bound** (`Full_B_Algorithm.md` Lemma 2.1(2)): an admissible simple
quotient of order `q` with `60^q ≤ 4^l` satisfies `2 q ≤ l`, so a degree-`l` point stabilizer
contributes at most `l / 2` candidates `M_P`. -/
theorem l0_candCount_le {q l : ℕ} (hpow : 60 ^ q ≤ 4 ^ l) (hl : 2 ≤ l) : 2 * q ≤ l :=
  (simple_quotient_count_bound (b := 2) hpow hl (le_refl 2)).1

/-- Ambient-degree cost of the classical scan: with block size `32 ≤ m`, per-candidate work budget
`(9 l³ + 2) 8^{l-1}` (`l0_invGates_le_degree`) and candidate-family size `l / 2 + 1`
(`l0_candCount_le`), the charged scan is polynomial in `inSize f a`. -/
theorem paStepL0PartAClP_cost_ambient (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)}
    (cand : CartProdCand f.natDegree) (hm : 32 ≤ cand.m) (dA : ℕ)
    (cands : List (L0CandData f.natDegree dA)) (hlen : cands.length ≤ cand.l / 2 + 1) :
    ∃ K : ℕ, (paStepL0PartAClP f a dA ((9 * cand.l ^ 3 + 2) * 8 ^ (cand.l - 1)) cands).cost O ≤
      K * (inSize f a + 2) ^ K := by
  obtain ⟨K0, hK0⟩ := hO.cost
  have hdeg : f.natDegree ≤ inSize f a :=
    (natDegree_le_polySize f).trans (Nat.le_add_right _ _)
  have hl : cand.l ≤ inSize f a := (cartProdCand_mul_le cand).2.1.trans hdeg
  have hbudget : (9 * cand.l ^ 3 + 2) * 8 ^ (cand.l - 1) ≤ 160 * inSize f a :=
    (l0_invGates_le_degree cand hm).trans (Nat.mul_le_mul_left 160 hdeg)
  have hk : cands.length * ((9 * cand.l ^ 3 + 2) * 8 ^ (cand.l - 1) + 1) + 1 ≤
      (inSize f a + 2) * (160 * inSize f a + 1) + 1 := by
    have h1 : cands.length ≤ inSize f a + 2 := by omega
    have h2 : (9 * cand.l ^ 3 + 2) * 8 ^ (cand.l - 1) + 1 ≤ 160 * inSize f a + 1 :=
      Nat.add_le_add_right hbudget 1
    exact Nat.add_le_add_right (Nat.mul_le_mul h1 h2) 1
  let G : ℕ → ℕ := fun X => ((X + 2) * (160 * X + 1) + 1) * (K0 * 3 ^ K0)
  obtain ⟨K, hK⟩ : PolyB G := by
    dsimp only [G]
    polyB_auto
  refine ⟨K, ?_⟩
  calc (paStepL0PartAClP f a dA ((9 * cand.l ^ 3 + 2) * 8 ^ (cand.l - 1)) cands).cost O
      ≤ (stepsLinP (cands.length * ((9 * cand.l ^ 3 + 2) * 8 ^ (cand.l - 1) + 1) + 1)).cost O := by
        unfold paStepL0PartAClP
        rw [Prog.cost_bind]
        simp
    _ ≤ (cands.length * ((9 * cand.l ^ 3 + 2) * 8 ^ (cand.l - 1) + 1) + 1) *
          (K0 * 3 ^ K0) := cost_stepsLinP (O := O) hK0 _
    _ ≤ ((inSize f a + 2) * (160 * inSize f a + 1) + 1) * (K0 * 3 ^ K0) :=
        Nat.mul_le_mul_right _ hk
    _ = G (inSize f a) := by
        dsimp only [G]
    _ ≤ K * (inSize f a + 2) ^ K := hK _

end Proofs

end GaloisGroups.E2E.Primitive.PhaseB_PA_Classical
