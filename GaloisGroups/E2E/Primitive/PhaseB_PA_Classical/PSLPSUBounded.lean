import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.SetupCore
import GaloisGroups.E2E.Primitive.Omega2fSLP.RyserPSL

set_option autoImplicit false

/-!
# Product-Action Projective `PSL` / `PSU`: `P₁` Curve Invariant and the Bounded Branch
(`PhaseB_PA_Classical.PSLPSUBounded`)

Two ingredients of the projective `PSL`/`PSU` `PA` branch:

1. `paPSLPSUP1CurveInvP`: the `P₁^{(m)}` trivariate curve invariant. The program scans the box
   `[0, d₁] × [0, d₂] × [0, d₃]` and evaluates the straight-line program `P : SLP 3` at the integer
   grid points in **exact integer arithmetic**, returning the first point with a nonzero value
   (`paPSLPSUP1CurveInvP_sound`, `paPSLPSUP1CurveInvP_none_iff`). The hitting theorem
   `paPSLPSUP1CurveInvP_hitting` transfers the Combinatorial Nullstellensatz bound
   `Omega2fSLP.p1_curve_hitting_bound` to the program: a nonzero trivariate polynomial with
   coefficient support in the box has a nonzero grid point, so the scan cannot fail.

2. `paPSLPSUBoundedProg`: the bounded-order subcase of the `PA` branch, `Core.landauLabP` at the
   `m^{10}` cutoff of `SetupCore.paThmB1CutP`. `paPSLPSUBoundedProg_isPABranchAlg` establishes the
   `Spec.lean` `IsPABranchAlg` contract for the subfamily
   `P = (fun f ℓ => Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 10)`.

   The cardinality bridges `card_le_pow_ten_of_card_le_PGammaL` and
   `card_le_pow_ten_of_card_le_PGammaU` show that this bounded subfamily contains every projective
   classical component of dimension `d ≤ 8`: the `m^{10}` cutoff of `SetupCore` is exactly the
   `d ≥ 9` regime.
-/

namespace GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

open Polynomial Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CartProdCore

open scoped LinearAlgebra.Projectivization Pointwise commutatorElement

/-! ## Section 1: Computable Definitions -/
section ComputableDefs

/-- Exact integer evaluation of an `SLP 3` at the integral point `(u, v, w)`. -/
def p1CurveEvalZ (P : SLP 3) (u v w : ℕ) : ℤ :=
  P.eval ![(u : ℤ), (v : ℤ), (w : ℤ)]

/-- The `P₁` box `[0, d₁] × [0, d₂] × [0, d₃]` in lexicographic order. -/
def p1CurveBoxPoints (d₁ d₂ d₃ : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (d₁ + 1)).flatMap fun u =>
    (List.range (d₂ + 1)).flatMap fun v =>
      (List.range (d₃ + 1)).map fun w => (u, v, w)

/-- One step of the `P₁` box scan: keep an existing hit, otherwise test the next point. -/
def p1CurveStep (P : SLP 3) :
    Option (ℕ × ℕ × ℕ × ℤ) → (ℕ × ℕ × ℕ) → GProg (Option (ℕ × ℕ × ℕ × ℤ))
  | some hit, _ => pure (some hit)
  | none, p =>
    match decide (p1CurveEvalZ P p.1 p.2.1 p.2.2 = 0) with
    | true => pure none
    | false => pure (some (p.1, p.2.1, p.2.2, p1CurveEvalZ P p.1 p.2.1 p.2.2))

/-- **`P₁^{(m)}` curve invariant search (`paPSLPSUP1CurveInvP`)**.

Scans `p1CurveBoxPoints d₁ d₂ d₃` with exact integer evaluation of `P` and returns the first grid
point `(u, v, w)` with `P(u, v, w) ≠ 0`, together with the exact value.

Uncharged local steps: `(d₁+1)(d₂+1)(d₃+1)` exact integer SLP evaluations of cost `P.size`
(charged by `stepsLinP`). -/
def paPSLPSUP1CurveInvP (P : SLP 3) (d₁ d₂ d₃ : ℕ) :
    GProg (Option (ℕ × ℕ × ℕ × ℤ)) := do
  stepsLinP ((d₁ + 1) * (d₂ + 1) * (d₃ + 1) * (P.size + 1) + 1)
  (p1CurveBoxPoints d₁ d₂ d₃).foldlM (p1CurveStep P) none

/-- **Bounded-order subcase of the `PA` branch (`paPSLPSUBoundedProg`)**:
Landau's labelled-root algorithm at the `m^{10}` cutoff of `paThmB1CutP`. -/
def paPSLPSUBoundedProg : BranchProg := fun f a => landauLabP f a (f.natDegree ^ 10)

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.p1CurveEvalZ
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.p1CurveBoxPoints
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.p1CurveStep
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPSLPSUP1CurveInvP
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPSLPSUBoundedProg

end ComputableDefs

noncomputable section Proofs

/-! ## Section 2: Membership in the `P₁` box -/
section BoxMembership

/-- Membership in the `P₁` box. -/
theorem mem_p1CurveBoxPoints {d₁ d₂ d₃ u v w : ℕ} :
    (u, v, w) ∈ p1CurveBoxPoints d₁ d₂ d₃ ↔ u ≤ d₁ ∧ v ≤ d₂ ∧ w ≤ d₃ := by
  simp only [p1CurveBoxPoints, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨u', hu', v', hv', w', hw', rfl, rfl, rfl⟩
    omega
  · rintro ⟨hu, hv, hw⟩
    exact ⟨u, by omega, v, by omega, w, by omega, rfl, rfl, rfl⟩

end BoxMembership

/-! ## Section 3: The exact `P₁` scan: soundness and the no-hit characterisation -/
section P1Scan

variable {O : GOracle}

/-- Once a hit is stored, the scan keeps it. -/
theorem p1CurveScan_stuck (P : SLP 3) (x : ℕ × ℕ × ℕ × ℤ) :
    ∀ ps : List (ℕ × ℕ × ℕ),
      (ps.foldlM (p1CurveStep P) (some x)).run O = some x
  | [] => rfl
  | p :: ps => by
    rw [List.foldlM_cons, Prog.run_bind]
    exact p1CurveScan_stuck P x ps

/-- A vanishing point advances the scan with `none`. -/
theorem p1CurveStep_zero (P : SLP 3) (p : ℕ × ℕ × ℕ)
    (hp : p1CurveEvalZ P p.1 p.2.1 p.2.2 = 0) :
    (p1CurveStep P none p).run O = none := by
  have h : decide (p1CurveEvalZ P p.1 p.2.1 p.2.2 = 0) = true := by simp [hp]
  simp only [p1CurveStep, h, Prog.run_pure']

/-- A nonvanishing point is stored as a hit. -/
theorem p1CurveStep_nonzero (P : SLP 3) (p : ℕ × ℕ × ℕ)
    (hp : p1CurveEvalZ P p.1 p.2.1 p.2.2 ≠ 0) :
    (p1CurveStep P none p).run O =
      some (p.1, p.2.1, p.2.2, p1CurveEvalZ P p.1 p.2.1 p.2.2) := by
  have h : decide (p1CurveEvalZ P p.1 p.2.1 p.2.2 = 0) = false := by simp [hp]
  simp only [p1CurveStep, h, Prog.run_pure']

/-- Any stored hit comes from a grid point with a nonzero exact value. -/
theorem p1CurveScan_sound (P : SLP 3) :
    ∀ (pts : List (ℕ × ℕ × ℕ)) {hit : ℕ × ℕ × ℕ × ℤ},
      (pts.foldlM (p1CurveStep P) none).run O = some hit →
      ∃ p ∈ pts, hit = (p.1, p.2.1, p.2.2, p1CurveEvalZ P p.1 p.2.1 p.2.2) ∧
        p1CurveEvalZ P p.1 p.2.1 p.2.2 ≠ 0
  | [], hit, h => by simp [List.foldlM] at h
  | p :: ps, hit, h => by
    rw [List.foldlM_cons] at h
    by_cases hp : p1CurveEvalZ P p.1 p.2.1 p.2.2 = 0
    · rw [Prog.run_bind, p1CurveStep_zero P p hp] at h
      obtain ⟨q, hq, hhit, hne⟩ := p1CurveScan_sound P ps h
      exact ⟨q, List.mem_cons_of_mem _ hq, hhit, hne⟩
    · rw [Prog.run_bind, p1CurveStep_nonzero P p hp, p1CurveScan_stuck] at h
      simp only [Option.some.injEq] at h
      exact ⟨p, List.mem_cons_self, h.symm, hp⟩

/-- If every grid point evaluates to zero, the scan returns `none`. -/
theorem p1CurveScan_complete (P : SLP 3) :
    ∀ pts : List (ℕ × ℕ × ℕ),
      (∀ p ∈ pts, p1CurveEvalZ P p.1 p.2.1 p.2.2 = 0) →
      (pts.foldlM (p1CurveStep P) none).run O = none
  | [], _ => rfl
  | p :: ps, h => by
    rw [List.foldlM_cons, Prog.run_bind, p1CurveStep_zero P p (h p List.mem_cons_self)]
    exact p1CurveScan_complete P ps (fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- The no-hit characterisation of the exact `P₁` scan. -/
theorem p1CurveScan_none_iff (P : SLP 3) :
    ∀ pts : List (ℕ × ℕ × ℕ),
      (pts.foldlM (p1CurveStep P) none).run O = none ↔
        ∀ p ∈ pts, p1CurveEvalZ P p.1 p.2.1 p.2.2 = 0
  | [] => by simp [List.foldlM]
  | p :: ps => by
    rw [List.foldlM_cons, Prog.run_bind]
    by_cases hp : p1CurveEvalZ P p.1 p.2.1 p.2.2 = 0
    · rw [p1CurveStep_zero P p hp, p1CurveScan_none_iff P ps]
      constructor
      · intro h q hq
        rcases List.mem_cons.1 hq with rfl | hq'
        · exact hp
        · exact h q hq'
      · intro h q hq
        exact h q (List.mem_cons_of_mem _ hq)
    · rw [p1CurveStep_nonzero P p hp, p1CurveScan_stuck]
      constructor
      · intro h; exact absurd h (by simp)
      · intro h; exact absurd (h p List.mem_cons_self) hp

/-- **Soundness of `paPSLPSUP1CurveInvP`**: a returned hit is a box point where the exact value is
nonzero. -/
theorem paPSLPSUP1CurveInvP_sound (hO : Level0Spec O) (P : SLP 3) (d₁ d₂ d₃ : ℕ)
    {hit : ℕ × ℕ × ℕ × ℤ} (hrun : (paPSLPSUP1CurveInvP P d₁ d₂ d₃).run O = some hit) :
    ∃ u v w r, hit = (u, v, w, r) ∧ u ≤ d₁ ∧ v ≤ d₂ ∧ w ≤ d₃ ∧
      r = p1CurveEvalZ P u v w ∧ r ≠ 0 := by
  unfold paPSLPSUP1CurveInvP at hrun
  rw [Prog.run_bind] at hrun
  obtain ⟨p, hmem, hhit, hne⟩ := p1CurveScan_sound P _ hrun
  obtain ⟨hu, hv, hw⟩ := mem_p1CurveBoxPoints.1 hmem
  exact ⟨p.1, p.2.1, p.2.2, p1CurveEvalZ P p.1 p.2.1 p.2.2, hhit, hu, hv, hw, rfl, hne⟩

/-- **No-hit characterisation of `paPSLPSUP1CurveInvP`**: it returns `none` exactly when the exact
value vanishes on the whole box. -/
theorem paPSLPSUP1CurveInvP_none_iff (hO : Level0Spec O) (P : SLP 3) (d₁ d₂ d₃ : ℕ) :
    (paPSLPSUP1CurveInvP P d₁ d₂ d₃).run O = none ↔
      ∀ u ≤ d₁, ∀ v ≤ d₂, ∀ w ≤ d₃, p1CurveEvalZ P u v w = 0 := by
  unfold paPSLPSUP1CurveInvP
  rw [Prog.run_bind, p1CurveScan_none_iff]
  constructor
  · intro h u hu v hv w hw
    exact h (u, v, w) (mem_p1CurveBoxPoints.2 ⟨hu, hv, hw⟩)
  · intro h p hp
    exact h p.1 (mem_p1CurveBoxPoints.1 hp).1 p.2.1 (mem_p1CurveBoxPoints.1 hp).2.1
      p.2.2 (mem_p1CurveBoxPoints.1 hp).2.2

/-- **Existence of a hit** from a nonzero grid point. -/
theorem paPSLPSUP1CurveInvP_some_of_exists (hO : Level0Spec O) (P : SLP 3) (d₁ d₂ d₃ : ℕ)
    (h : ∃ u ≤ d₁, ∃ v ≤ d₂, ∃ w ≤ d₃, p1CurveEvalZ P u v w ≠ 0) :
    ∃ hit, (paPSLPSUP1CurveInvP P d₁ d₂ d₃).run O = some hit := by
  by_contra hno
  have hnone : (paPSLPSUP1CurveInvP P d₁ d₂ d₃).run O = none := by
    cases hr : (paPSLPSUP1CurveInvP P d₁ d₂ d₃).run O with
    | none => rfl
    | some hit => exact absurd ⟨hit, hr⟩ hno
  rw [paPSLPSUP1CurveInvP_none_iff hO] at hnone
  obtain ⟨u, hu, v, hv, w, hw, hne⟩ := h
  exact hne (hnone u hu v hv w hw)

/-- `stepsLinP k` asks exactly `k` oracle queries. -/
theorem queries_stepsLinP' (O : GOracle) : ∀ k : ℕ, (stepsLinP k).queries O = k
  | 0 => rfl
  | k + 1 => by
    have ih : (stepsLinP k).queries O = k := queries_stepsLinP' O k
    change 1 + (stepsLinP k).queries O = k + 1
    omega

/-- Exact query count and cost of `paPSLPSUP1CurveInvP` (all steps are local bookkeeping). -/
theorem paPSLPSUP1CurveInvP_cost (hO : Level0Spec O) {K₀ : ℕ}
    (hK₀ : ∀ q : Query, O.cost q ≤ K₀ * (q.size + 2) ^ K₀) (P : SLP 3) (d₁ d₂ d₃ : ℕ) :
    (paPSLPSUP1CurveInvP P d₁ d₂ d₃).queries O =
        (d₁ + 1) * (d₂ + 1) * (d₃ + 1) * (P.size + 1) + 1 ∧
      (paPSLPSUP1CurveInvP P d₁ d₂ d₃).cost O ≤
        ((d₁ + 1) * (d₂ + 1) * (d₃ + 1) * (P.size + 1) + 1) * (K₀ * 3 ^ K₀) := by
  have hstep0 : ∀ (acc : Option (ℕ × ℕ × ℕ × ℤ)) (p : ℕ × ℕ × ℕ),
      (p1CurveStep P acc p).queries O = 0 ∧ (p1CurveStep P acc p).cost O = 0 := by
    intro acc p
    rcases acc with _ | hit
    · simp only [p1CurveStep]
      split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  have hcostAcc : ∀ (pts : List (ℕ × ℕ × ℕ)) (acc : Option (ℕ × ℕ × ℕ × ℤ)),
      (pts.foldlM (p1CurveStep P) acc).queries O = 0 ∧
        (pts.foldlM (p1CurveStep P) acc).cost O = 0 := by
    intro pts
    induction pts with
    | nil => intro acc; exact ⟨rfl, rfl⟩
    | cons p ps ih =>
      intro acc
      rw [List.foldlM_cons, Prog.queries_bind, Prog.cost_bind]
      have h0 := hstep0 acc p
      rw [h0.1, h0.2, Nat.zero_add, Nat.zero_add]
      exact ih _
  unfold paPSLPSUP1CurveInvP
  rw [Prog.queries_bind, Prog.cost_bind]
  have h0 := hcostAcc (p1CurveBoxPoints d₁ d₂ d₃) none
  rw [h0.1, h0.2, add_zero, add_zero]
  exact ⟨queries_stepsLinP' O _, cost_stepsLinP hK₀ _⟩

end P1Scan

/-! ## Section 4: The `P₁` hitting theorem -/
section P1Hitting

variable {O : GOracle}

/-- **`P₁^{(m)}` hitting theorem for `paPSLPSUP1CurveInvP`**: if the straight-line program `P`
computes the trivariate polynomial `∑ c_{ijk} u^i v^j w^k` on the box and some coefficient with
`i ≤ d₁`, `j ≤ d₂`, `k ≤ d₃` is nonzero, then the scan returns a hit
(`Omega2fSLP.p1_curve_hitting_bound`). -/
theorem paPSLPSUP1CurveInvP_hitting (hO : Level0Spec O) (P : SLP 3) (d₁ d₂ d₃ : ℕ)
    (c : ℕ → ℕ → ℕ → ℤ)
    (hP : ∀ u v w, u ≤ d₁ → v ≤ d₂ → w ≤ d₃ →
      (p1CurveEvalZ P u v w : ℂ) =
        ∑ i ∈ Finset.range (d₁ + 1), ∑ j ∈ Finset.range (d₂ + 1),
          ∑ k ∈ Finset.range (d₃ + 1),
            (c i j k : ℂ) * (u : ℂ) ^ i * (v : ℂ) ^ j * (w : ℂ) ^ k)
    (hne : ∃ i ≤ d₁, ∃ j ≤ d₂, ∃ k ≤ d₃, c i j k ≠ 0) :
    ∃ hit, (paPSLPSUP1CurveInvP P d₁ d₂ d₃).run O = some hit := by
  obtain ⟨i, hi, j, hj, k, hk, hc⟩ := hne
  have hneC : ∃ i ≤ d₁, ∃ j ≤ d₂, ∃ k ≤ d₃, (c i j k : ℂ) ≠ 0 :=
    ⟨i, hi, j, hj, k, hk, by exact_mod_cast hc⟩
  obtain ⟨u, hu, v, hv, w, hw, hpoly⟩ :=
    Omega2fSLP.p1_curve_hitting_bound d₁ d₂ d₃ (fun i j k => (c i j k : ℂ)) hneC
  have hz : p1CurveEvalZ P u v w ≠ 0 := by
    intro h0
    apply hpoly
    rw [← hP u v w hu hv hw, h0]
    simp
  exact paPSLPSUP1CurveInvP_some_of_exists hO P d₁ d₂ d₃ ⟨u, hu, v, hv, w, hw, hz⟩

end P1Hitting

/-! ## Section 5: The bounded-order branch and the `IsPABranchAlg` contract -/
section BoundedBranch

variable {O : GOracle}

/-- The cutoff `n^{10}` is positive for a monic irreducible input. -/
theorem paPSLPSUBoundedProg_cutoff_pos {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) : 1 ≤ f.natDegree ^ 10 := by
  have hdeg : 0 < f.natDegree := by
    rcases Nat.eq_zero_or_pos f.natDegree with h | h
    · exfalso
      have hc : f = 1 := by
        have hcoeff : f.coeff 0 = 1 := by
          rw [← h]
          exact hg.1
        rw [Polynomial.eq_C_of_natDegree_eq_zero h, hcoeff, Polynomial.C_1]
      exact hg.2.1.not_isUnit (hc ▸ isUnit_one)
    · exact h
  exact Nat.one_le_pow 10 f.natDegree (by omega)

/-- **Soundness of `paPSLPSUBoundedProg`**: every returned generating list generates `GalLab f ℓ`. -/
theorem paPSLPSUBoundedProg_sound (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {ℓ : Labelling f} (hg : GoodInput f a ℓ) :
    ∀ gens, (paPSLPSUBoundedProg f a).run O = some gens → genGroup gens = GalLab f ℓ := by
  intro gens hrun
  have hspec := landauLab_spec (O := O) hO (GoodInput.sepInput hg)
    (paPSLPSUBoundedProg_cutoff_pos hg)
  have hnotnone : (paPSLPSUBoundedProg f a).run O ≠ none := by rw [hrun]; simp
  have hle : Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 10 := by
    by_contra hlt
    push Not at hlt
    exact hnotnone (hspec.2 hlt)
  obtain ⟨els, hels, hnd, hmem⟩ := hspec.1 hle
  change (landauLabP f a (f.natDegree ^ 10)).run O = some gens at hrun
  rw [hels] at hrun
  simp only [Option.some.injEq] at hrun
  subst hrun
  exact (genGroup_eq_and_card_of_elements hnd hmem).1

/-- **Completeness of `paPSLPSUBoundedProg`** below the cutoff. -/
theorem paPSLPSUBoundedProg_complete (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hcard : Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 10) :
    ∃ gens, (paPSLPSUBoundedProg f a).run O = some gens ∧ genGroup gens = GalLab f ℓ := by
  obtain ⟨els, hels, hnd, hmem⟩ :=
    (landauLab_spec (O := O) hO (GoodInput.sepInput hg) (paPSLPSUBoundedProg_cutoff_pos hg)).1 hcard
  exact ⟨els, hels, (genGroup_eq_and_card_of_elements hnd hmem).1⟩

/-- `paPSLPSUBoundedProg` returns `none` above the cutoff. -/
theorem paPSLPSUBoundedProg_none (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {ℓ : Labelling f} (hg : GoodInput f a ℓ) (hcard : f.natDegree ^ 10 < Nat.card (GalLab f ℓ)) :
    (paPSLPSUBoundedProg f a).run O = none :=
  (landauLab_spec (O := O) hO (GoodInput.sepInput hg)
    (paPSLPSUBoundedProg_cutoff_pos hg)).2 hcard

/-- Uniform `PolyB` cost bound for `paPSLPSUBoundedProg`. -/
theorem paPSLPSUBoundedProg_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)),
      (paPSLPSUBoundedProg f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K, hK⟩ := landauLab_cost (O := O) hO hA
  have hG : PolyB (fun X => K * (X ^ 10 + X + 2) ^ K) :=
    polyB_mul (polyB_const K)
      (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 10) polyB_id)
        (polyB_const 2)) K)
  obtain ⟨K', hK'⟩ := hG
  refine ⟨K', fun f a => ?_⟩
  have hdeg : f.natDegree ≤ inSize f a :=
    (natDegree_le_polySize f).trans (by simp [inSize])
  have hpow : f.natDegree ^ 10 ≤ (inSize f a) ^ 10 := Nat.pow_le_pow_left hdeg 10
  calc (paPSLPSUBoundedProg f a).cost O ≤
        K * (f.natDegree ^ 10 + inSize f a + 2) ^ K := hK f a _
    _ ≤ K * ((inSize f a) ^ 10 + inSize f a + 2) ^ K := by
        refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) K)
    _ ≤ K' * (inSize f a + 2) ^ K' := hK' (inSize f a)

/-- **`Spec.lean` `IsPABranchAlg` contract for the bounded-order subfamily of the `PA` branch.** -/
theorem paPSLPSUBoundedProg_isPABranchAlg :
    IsPABranchAlg (fun f ℓ => Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 10) paPSLPSUBoundedProg := by
  intro O hO
  refine ⟨fun _hAut _hLit _hPrimLit f a ℓ hg _hprim => ⟨?_, ?_⟩,
    fun hA => paPSLPSUBoundedProg_cost hO hA⟩
  · intro gens hrun
    exact paPSLPSUBoundedProg_sound hO hg gens hrun
  · intro _hPA hP
    obtain ⟨gens, hrun, -⟩ := paPSLPSUBoundedProg_complete hO hg hP
    exact ⟨gens, hrun⟩

end BoundedBranch

/-! ## Section 6: The `m^{10}` cutoff is the small-dimension regime -/
section DimensionBridges

/-- Ambient inclusion `PΓU(V, B) ≤ PΓL(V)`. -/
theorem PGammaU_le_PGammaL' {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : V → V → K) : PGammaU K V B ≤ PGammaL K V := by
  rintro π ⟨g, hg, h⟩
  exact ⟨g, hg.1, h⟩

/-- Exponent comparison for `PSL`: `d² ≤ 10(d-1)` for `2 ≤ d ≤ 8`. -/
private theorem sq_le_ten_mul_sub_one {d : ℕ} (hd : 2 ≤ d) (hd8 : d ≤ 8) :
    d * d ≤ 10 * (d - 1) := by
  have h : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Exponent comparison for `PSU`: `2 d² ≤ 10(2d-3)` for `2 ≤ d ≤ 8`. -/
private theorem two_sq_le_ten_mul {d : ℕ} (hd : 2 ≤ d) (hd8 : d ≤ 8) :
    2 * d * d ≤ 10 * (2 * d - 3) := by
  have h : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **`PSL` cardinality bridge**: a subgroup `H ≤ PΓL_d(q)` in dimension `d ≤ 8` has order at most
`|PG(d-1, q)|^{10}`; the `m^{10}` cutoff of `paThmB1CutP` covers exactly this range. -/
theorem card_le_pow_ten_of_card_le_PGammaL {p e d : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd : 2 ≤ d)
    (hd8 : d ≤ 8)
    (H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e))))
    (hH : H ≤ PGammaL (GaloisField p e) (Fin d → GaloisField p e)) :
    Nat.card H ≤ Nat.card (ℙ (GaloisField p e) (Fin d → GaloisField p e)) ^ 10 := by
  let _ : Fintype (GaloisField p e) := Fintype.ofFinite _
  have hPG : (p ^ e) ^ (d - 1) ≤ Nat.card (ℙ (GaloisField p e) (Fin d → GaloisField p e)) := by
    rw [← Fintype.card_eq_nat_card.trans (GaloisField.card p e (by omega))]
    exact card_PG_ge (by omega)
  have h1 : Nat.card H ≤ Nat.card (PGammaL (GaloisField p e) (Fin d → GaloisField p e)) :=
    Subgroup.card_le_of_le hH
  have h2 : Nat.card (PGammaL (GaloisField p e) (Fin d → GaloisField p e)) < (p ^ e) ^ (d * d) :=
    card_PGammaL_lt_pow he hd
  have h3 : (p ^ e) ^ (d * d) ≤ (p ^ e) ^ (10 * (d - 1)) :=
    Nat.pow_le_pow_right (Nat.pow_pos (Fact.out (p := Nat.Prime p)).pos)
      (sq_le_ten_mul_sub_one hd hd8)
  have h4 : (p ^ e) ^ (10 * (d - 1)) = ((p ^ e) ^ (d - 1)) ^ 10 := by
    rw [mul_comm 10, pow_mul]
  have hmain : Nat.card H < Nat.card (ℙ (GaloisField p e) (Fin d → GaloisField p e)) ^ 10 :=
    calc Nat.card H ≤ Nat.card (PGammaL (GaloisField p e) (Fin d → GaloisField p e)) := h1
      _ < (p ^ e) ^ (d * d) := h2
      _ ≤ (p ^ e) ^ (10 * (d - 1)) := h3
      _ = ((p ^ e) ^ (d - 1)) ^ 10 := h4
      _ ≤ Nat.card (ℙ (GaloisField p e) (Fin d → GaloisField p e)) ^ 10 :=
          Nat.pow_le_pow_left hPG 10
  exact le_of_lt hmain

/-- **`PSU` cardinality bridge**: a subgroup `H ≤ PΓU_d(q₀²)` in dimension `d ≤ 8` has order at most
`|S|^{10}` on the isotropic points `S`. -/
theorem card_le_pow_ten_of_card_le_PGammaU {p f d : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd : 2 ≤ d)
    (hd8 : d ≤ 8)
    (σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f)) (hσ : σ.symm = σ)
    (hne : σ ≠ RingEquiv.refl _)
    (B : (Fin d → GaloisField p (2 * f)) → (Fin d → GaloisField p (2 * f)) → GaloisField p (2 * f))
    (hB : IsHermitianForm σ B)
    (H : Subgroup (Perm (ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)))))
    (hH : H ≤ PGammaU (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B) :
    Nat.card H ≤
      Nat.card {P : ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) //
        B P.rep P.rep = 0} ^ 10 := by
  let _ : Fintype (GaloisField p (2 * f)) := Fintype.ofFinite _
  have hS := card_S_unitary_ge (p := p) (f := f) (d := d) hf hd σ hσ hne B hB
  have h1 : Nat.card H ≤
      Nat.card (PGammaL (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f))) :=
    Subgroup.card_le_of_le (hH.trans (PGammaU_le_PGammaL' B))
  have h2 : Nat.card (PGammaL (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f))) <
      (p ^ (2 * f)) ^ (d * d) := card_PGammaL_lt_pow (by omega) hd
  have hexp : (p ^ (2 * f)) ^ (d * d) = (p ^ f) ^ (2 * d * d) := by
    rw [show p ^ (2 * f) = (p ^ f) ^ 2 by rw [mul_comm 2 f, pow_mul], pow_mul]
    ring_nf
  have h3 : (p ^ f) ^ (2 * d * d) ≤ (p ^ f) ^ (10 * (2 * d - 3)) :=
    Nat.pow_le_pow_right (Nat.pow_pos (Fact.out (p := Nat.Prime p)).pos)
      (two_sq_le_ten_mul hd hd8)
  have h4 : (p ^ f) ^ (10 * (2 * d - 3)) = ((p ^ f) ^ (2 * d - 3)) ^ 10 := by
    rw [mul_comm 10, pow_mul]
  have hmain : Nat.card H <
      Nat.card {P : ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) //
        B P.rep P.rep = 0} ^ 10 :=
    calc Nat.card H ≤
          Nat.card (PGammaL (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f))) := h1
      _ < (p ^ (2 * f)) ^ (d * d) := h2
      _ = (p ^ f) ^ (2 * d * d) := hexp
      _ ≤ (p ^ f) ^ (10 * (2 * d - 3)) := h3
      _ = ((p ^ f) ^ (2 * d - 3)) ^ 10 := h4
      _ ≤ Nat.card {P : ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) //
          B P.rep P.rep = 0} ^ 10 := Nat.pow_le_pow_left hS 10
  exact le_of_lt hmain

/-- **The cutoff is the `d ≥ 9` threshold**: for `H ≤ PΓL` with `|PG|^{10} < |H|`, one has `9 ≤ d`
(`SetupCore.d_ge_nine_of_card_PG_gt_pow10`), so the bounded branch and the `d ≥ 9` invariants of
`PSLPSUFlagInv` cover the projective `PSL` branch jointly. -/
theorem paPSL_dim_ge_nine_of_card_gt {p e d : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd : 2 ≤ d)
    (H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e))))
    (hH : H ≤ PGammaL (GaloisField p e) (Fin d → GaloisField p e))
    (hcard : Nat.card (ℙ (GaloisField p e) (Fin d → GaloisField p e)) ^ 10 < Nat.card H) :
    9 ≤ d :=
  d_ge_nine_of_card_PG_gt_pow10 he hd H hH hcard

/-- **The cutoff is the `d ≥ 9` threshold (`PSU`)**. -/
theorem paPSU_dim_ge_nine_of_card_gt {p f d : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd : 2 ≤ d)
    (σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f)) (hσ : σ.symm = σ)
    (hne : σ ≠ RingEquiv.refl _)
    (B : (Fin d → GaloisField p (2 * f)) → (Fin d → GaloisField p (2 * f)) → GaloisField p (2 * f))
    (hB : IsHermitianForm σ B)
    (H : Subgroup (Perm (ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)))))
    (hH : H ≤ PGammaU (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B)
    (hcard : Nat.card {P : ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) //
      B P.rep P.rep = 0} ^ 10 < Nat.card H) :
    9 ≤ d :=
  d_ge_nine_of_card_unitary_gt_pow10 hf hd σ hσ hne B hB H hH hcard

end DimensionBridges

end Proofs

end GaloisGroups.E2E.Primitive.PhaseB_PA_Classical
