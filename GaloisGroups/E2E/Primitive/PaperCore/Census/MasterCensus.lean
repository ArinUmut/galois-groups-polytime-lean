/-
The master census: the unified order--degree census of `thm:census` and the
uniform exponent summary of `thm:uniform`.

This file is the `cn05` capstone of the `Census` pillar.  It imports the four
component files

* `SporadicCensus` (part (1): the 27 sporadic and Tits groups),
* `ExceptionalCensus` (part (2): the ten exceptional Lie families),
* `ClassicalCutoffs` (part (5): the bounded-rank classical groups),
* `ChebyshevExponents` (the Chebyshev input and the branch exponents),

and collects their conclusions into one interface.  Two shapes are used
throughout:

* `CensusBound aut mmin c` (over `ℕ`) and `CensusBoundR aut mmin c` (over `ℝ`)
  say `aut < mmin ^ c`, the numerical content of one census row;
* `uniformExponent` is the exponent `144` of `thm:uniform`, and every branch
  exponent of the pipeline is proved to be at most it.

Every statement is proved from the component files; no new arithmetic is
assumed and no axiom is introduced.
-/

import GaloisGroups.E2E.Primitive.PaperCore.Census.SporadicCensus
import GaloisGroups.E2E.Primitive.PaperCore.Census.ExceptionalCensus
import GaloisGroups.E2E.Primitive.PaperCore.Census.ClassicalCutoffs
import GaloisGroups.E2E.Primitive.PaperCore.Census.ChebyshevExponents

namespace GaloisGroups.E2E.Primitive.PaperCore.Census

/-! ## 1. A common shape for one census row -/

/-- The numerical content of a census row over `ℕ`: `aut` bounds `|Aut T|` from
above, `mmin` bounds `m_min(T)` from below, and `c` is the exponent. -/
def CensusBound (aut mmin c : ℕ) : Prop := aut < mmin ^ c

/-- The same bound over `ℝ`, for the Lie-type families whose orders are powers
of `q`. -/
def CensusBoundR (aut mmin : ℝ) (c : ℕ) : Prop := aut < mmin ^ c

/-- Weakening the exponent of a census row over `ℕ`, using `m_min ≥ 1`. -/
theorem censusBound_weaken {aut mmin c C : ℕ} (h : CensusBound aut mmin c)
    (hm : 1 ≤ mmin) (hc : c ≤ C) : CensusBound aut mmin C :=
  lt_of_lt_of_le h (pow_le_pow_right' hm hc)

/-- Weakening the exponent of a census row over `ℝ`. -/
theorem censusBoundR_weaken {aut mmin : ℝ} {c C : ℕ} (h : CensusBoundR aut mmin c)
    (hm : 1 ≤ mmin) (hc : c ≤ C) : CensusBoundR aut mmin C :=
  lt_of_lt_of_le h (pow_le_pow_right₀ hm hc)

/-! ## 2. The four parts, normalized to the exponent `8`

`thm:census` uses different powers in its parts: `7` for the sporadic groups,
`5` for the exceptional families, `8` for the classical groups.  Each is at most
`m_min^8`, the exponent that the reduction to `|X| < N^8` consumes.
-/

/-- Part (1): the sporadic and Tits groups satisfy `|Aut T| < m_min^7`. -/
theorem sporadic_census_seven (g : Sporadic) : CensusBound g.autOrder g.minDegree 7 :=
  Sporadic.autOrder_lt_minDegree_pow_seven g

/-- Part (1) in the exponent-`8` form, obtained from the sharp exponent `7` by
monotonicity. -/
theorem sporadic_census_eight (g : Sporadic) : CensusBound g.autOrder g.minDegree 8 :=
  censusBound_weaken (sporadic_census_seven g) (Sporadic.one_le_minDegree g) (by norm_num)

/-- Part (1) through the reduction `eq:rd-census-reduction`: a primitive almost
simple group of degree `N` with sporadic socle has order `|X| < N^8`. -/
theorem sporadic_reduction_eight (g : Sporadic) {X N : ℕ} (hX : X ≤ g.autOrder)
    (hN : g.minDegree ≤ N) : X < N ^ 8 :=
  census_reduction hX hN (Sporadic.autOrder_lt_minDegree_pow_eight g)

/-- Part (2): an exceptional family satisfies `|Aut T| < m_min^5`. -/
theorem exceptional_census_five (F : ExceptionalFamily) {q aut mmin : ℝ} (hq : 2 ≤ q)
    (haut : aut < q ^ F.orderExp) (hmmin : q ^ F.mminExp < mmin) :
    CensusBoundR aut mmin 5 :=
  F.aut_lt_mmin_pow_five' hq haut hmmin

/-- Part (2) in the exponent-`8` form. -/
theorem exceptional_census_eight (F : ExceptionalFamily) {q aut mmin : ℝ} (hq : 2 ≤ q)
    (haut : aut < q ^ F.orderExp) (hmmin : q ^ F.mminExp < mmin) :
    CensusBoundR aut mmin 8 :=
  F.aut_lt_mmin_pow_eight (by linarith) haut hmmin

/-- Part (5): a bounded-rank classical row satisfies `|Aut T| < m_min^8`. -/
theorem classical_census_eight {q f c mmin Aut : ℝ} {D e : ℕ} (hq : 2 ≤ q) (hc0 : 0 < c)
    (hc : c ≤ 3.3) (hf : 0 < f) (hfq : f < q) (hAut : Aut < c * f * q ^ D)
    (hm : 5 ≤ 8 * e - D) (hmmin : q ^ e < mmin) : CensusBoundR Aut mmin 8 :=
  ClassicalCutoffs.table_classical_cutoff hq hc0 hc hf hfq hAut hm hmmin

/-- The `PΩ₈⁺(q)` triality row of part (3). -/
theorem triality_census_eight {q f mmin Aut : ℝ} (hq : 4 ≤ q) (hf : 0 < f)
    (h6f : 6 * f < q ^ 2) (hAut : Aut < 6.6 * f * q ^ 28) (hmmin : q ^ 6 < mmin) :
    CensusBoundR Aut mmin 8 :=
  ClassicalCutoffs.triality_cutoff hq hf h6f hAut hmmin

/-- The seven small classical groups whose `m_min` lies below the tabulated
`q^e`; the exponent-`8` bound holds for each of them numerically. -/
theorem classical_small_pairs :
    (120 : ℕ) < 5 ^ 8 ∧ (336 : ℕ) < 7 ^ 8 ∧ (1440 : ℕ) < 6 ^ 8 ∧
    (1320 : ℕ) < 11 ^ 8 ∧ (40320 : ℕ) < 8 ^ 8 ∧ (756000 : ℕ) < 50 ^ 8 ∧
    (51840 : ℕ) < 27 ^ 8 :=
  ClassicalCutoffs.seven_small_classical_pairs

/-- `lem:rd-small-types`: a primitive almost simple group with `|T| ≥ 60`,
`|G| ≤ 2|T|^2|Out T|` and `|Out T| < 2 log₂ |T|` has `|G| < |T|^3`. -/
theorem small_types_census {T out G : ℕ} (hT : 60 ≤ T) (hG : G ≤ 2 * T ^ 2 * out)
    (hout : out < 2 * Nat.log 2 T) : G < T ^ 3 :=
  ClassicalCutoffs.small_types_order_bound' hT hG hout

/-! ## 3. The master census

The three families live over different types (`Sporadic`, `ExceptionalFamily`,
`ℝ`), so the unified statement is the conjunction of the three universally
quantified bounds.
-/

/-- `thm:census`, parts (1), (2) and (5), in the uniform exponent-`8` form. -/
theorem master_census :
    (∀ g : Sporadic, CensusBound g.autOrder g.minDegree 8) ∧
    (∀ (F : ExceptionalFamily) (q aut mmin : ℝ), 2 ≤ q → aut < q ^ F.orderExp →
      q ^ F.mminExp < mmin → CensusBoundR aut mmin 8) ∧
    (∀ (q f c mmin Aut : ℝ) (D e : ℕ), 2 ≤ q → 0 < c → c ≤ 3.3 → 0 < f → f < q →
      Aut < c * f * q ^ D → 5 ≤ 8 * e - D → q ^ e < mmin →
        CensusBoundR Aut mmin 8) := by
  refine ⟨fun g => sporadic_census_eight g, ?_, ?_⟩
  · intro F _q _aut _mmin hq haut hmmin
    exact exceptional_census_eight F hq haut hmmin
  · intro _q _f _c _mmin _Aut _D _e hq hc hc33 hf hfq hAut hm hmmin
    exact classical_census_eight hq hc hc33 hf hfq hAut hm hmmin

/-- The sharp exponents of `thm:census` for the sporadic groups (`7`) and the
exceptional families (`5`). -/
theorem master_census_sharp :
    (∀ g : Sporadic, CensusBound g.autOrder g.minDegree 7) ∧
    (∀ (F : ExceptionalFamily) (q aut mmin : ℝ), 2 ≤ q → aut < q ^ F.orderExp →
      q ^ F.mminExp < mmin → CensusBoundR aut mmin 5) :=
  ⟨fun g => sporadic_census_seven g, fun F _q _aut _mmin hq haut hmmin =>
    exceptional_census_five F hq haut hmmin⟩

/-- The reduction `eq:rd-census-reduction`, specialized to the exponent `8`:
if `|Aut T| < m^8` and `m ≤ N`, then every `X ≤ |Aut T|` satisfies `X < N^8`. -/
theorem census_reduction_eight {autOrder m N X : ℕ} (hX : X ≤ autOrder) (hmN : m ≤ N)
    (hc : autOrder < m ^ 8) : X < N ^ 8 :=
  census_reduction hX hmN hc

/-! ## 4. The uniform exponent

`thm:uniform` states the pipeline cost `O(n^{144} s^3)`.  Every branch
exponent computed in `ChebyshevExponents` is at most `144`, which is what the
summary below records.
-/

open ChebyshevExponents

/-- The uniform exponent `n^{144}` of `thm:uniform`. -/
def uniformExponent : ℕ := 144

theorem uniformExponent_eq : uniformExponent = 144 := rfl

/-- Route I, `AS`: `O(n^{34} s^3)` fits in the uniform exponent. -/
theorem route1_as_le_uniform : 34 ≤ uniformExponent := by decide

/-- Route I, `PA`: `O(n^{43} s^3)` fits in the uniform exponent. -/
theorem route1_pa_le_uniform : 43 ≤ uniformExponent := by decide

/-- Route II, core `AS`: `O(n^{10} s^3)` fits in the uniform exponent. -/
theorem route2_core_as_le_uniform : 10 ≤ uniformExponent := by decide

/-- Route II, core `PA`: `O(n^{19} s^3)` fits in the uniform exponent. -/
theorem route2_core_pa_le_uniform : 19 ≤ uniformExponent := by decide

/-- Route II end to end: `O(n^{25} s^3)` fits in the uniform exponent. -/
theorem route2_e2e_le_uniform : 25 ≤ uniformExponent := by decide

/-- The Landau branch: `O(n^{121} s^3)` fits in the uniform exponent. -/
theorem landau_le_uniform : 121 ≤ uniformExponent := by decide

/-- Route I, `AS`, from the cost computation itself: `9·2 + 3·5 + 1 ≤ 144`. -/
theorem route1_as_cost_le_uniform : 9 * 2 + 3 * 5 + 1 ≤ uniformExponent :=
  le_trans route1_as_exp (by decide)

/-- Route I, `PA`: `9·3 + 3·5 + 1 ≤ 144`. -/
theorem route1_pa_cost_le_uniform : 9 * 3 + 3 * 5 + 1 ≤ uniformExponent :=
  le_trans route1_pa_exp (by decide)

/-- Route II, core `AS`: `9 + 1 ≤ 144`. -/
theorem route2_core_as_cost_le_uniform : 9 + 1 ≤ uniformExponent :=
  le_trans route2_core_as_exp (by decide)

/-- Route II, core `PA`: `18 + 1 ≤ 144`. -/
theorem route2_core_pa_cost_le_uniform : 18 + 1 ≤ uniformExponent :=
  le_trans route2_core_pa_exp (by decide)

/-- Route II end to end: `24 + 1 ≤ 144`. -/
theorem route2_e2e_cost_le_uniform : 24 + 1 ≤ uniformExponent :=
  le_trans route2_e2e_exp (by decide)

/-- The Landau branch from the cost computation: `12·10 + 1 ≤ 144`. -/
theorem landau_cost_le_uniform : 12 * 10 + 1 ≤ uniformExponent :=
  le_trans landau_exp (by decide)

/-- The dominating branch `e = 8 + log₁₂ 8` also fits: `15 e + 3 + 8 < 144`. -/
theorem dominating_le_uniform :
    12 * dominatingExp + 3 * (dominatingExp + 1) + 8 < (uniformExponent : ℝ) := by
  simpa [uniformExponent] using dominating_uniform_lt

/-- All the integer branch exponents of the pipeline, collected: each is at most
the uniform exponent. -/
theorem all_branch_exponents_le_uniform :
    (9 * 2 + 3 * 5 + 1 ≤ uniformExponent) ∧
    (9 * 3 + 3 * 5 + 1 ≤ uniformExponent) ∧
    (9 + 1 ≤ uniformExponent) ∧
    (18 + 1 ≤ uniformExponent) ∧
    (24 + 1 ≤ uniformExponent) ∧
    (12 * 10 + 1 ≤ uniformExponent) :=
  ⟨route1_as_cost_le_uniform, route1_pa_cost_le_uniform, route2_core_as_cost_le_uniform,
    route2_core_pa_cost_le_uniform, route2_e2e_cost_le_uniform, landau_cost_le_uniform⟩

/-! ## 5. The unified pipeline cost

The branch costs are combined with `costBound_add`, which takes the maximum of
the exponents.  Since the largest branch exponent is `144`, the whole pipeline
is `O(n^{144} s^3)`.
-/

/-- Re-export of the assembled pipeline cost `O(n^{144} s^3)`. -/
theorem pipeline_cost_uniform {front landau branches : ℕ → ℕ → ℝ}
    (h1 : CostBound 25 front) (h2 : CostBound 121 landau) (h3 : CostBound 144 branches) :
    CostBound 144 (fun n s => front n s + landau n s + branches n s) :=
  pipeline_cost h1 h2 h3

/-- Route II: a front end of exponent `25` with core stages of exponents `10`
and `19` stays `O(n^{25} s^3)`. -/
theorem route2_unified_cost {front coreAS corePA : ℕ → ℕ → ℝ}
    (h1 : CostBound 25 front) (h2 : CostBound 10 coreAS) (h3 : CostBound 19 corePA) :
    CostBound 25 (fun n s => front n s + coreAS n s + corePA n s) := by
  have h23 : CostBound 19 (fun n s => coreAS n s + corePA n s) :=
    costBound_mono (costBound_add h2 h3) (by decide)
  have h := costBound_add h1 h23
  have h' : CostBound 25 (fun n s => front n s + (coreAS n s + corePA n s)) :=
    costBound_mono h (by decide)
  simpa [add_assoc] using h'

/-- The full pipeline: the Route I/II branches `34`, `43`, `10`, `19`, `25`, the
Landau branch `121` and the remaining branches `144` sum to `O(n^{144} s^3)`.
This is the consolidated form of `thm:uniform` over all branch costs. -/
theorem unified_pipeline_cost {f1 f2 f3 f4 f5 f6 f7 : ℕ → ℕ → ℝ}
    (h1 : CostBound 34 f1) (h2 : CostBound 43 f2) (h3 : CostBound 10 f3)
    (h4 : CostBound 19 f4) (h5 : CostBound 25 f5) (h6 : CostBound 121 f6)
    (h7 : CostBound 144 f7) :
    CostBound 144
      (fun n s => f1 n s + f2 n s + f3 n s + f4 n s + f5 n s + f6 n s + f7 n s) := by
  have h12 : CostBound 43 (fun n s => f1 n s + f2 n s) :=
    costBound_mono (costBound_add h1 h2) (by decide)
  have h123 : CostBound 43 (fun n s => f1 n s + f2 n s + f3 n s) :=
    costBound_mono (costBound_add h12 h3) (by decide)
  have h1234 : CostBound 43 (fun n s => f1 n s + f2 n s + f3 n s + f4 n s) :=
    costBound_mono (costBound_add h123 h4) (by decide)
  have h12345 : CostBound 43
      (fun n s => f1 n s + f2 n s + f3 n s + f4 n s + f5 n s) :=
    costBound_mono (costBound_add h1234 h5) (by decide)
  have h123456 : CostBound 121
      (fun n s => f1 n s + f2 n s + f3 n s + f4 n s + f5 n s + f6 n s) :=
    costBound_mono (costBound_add h12345 h6) (by decide)
  have h1234567 : CostBound 144
      (fun n s => f1 n s + f2 n s + f3 n s + f4 n s + f5 n s + f6 n s + f7 n s) :=
    costBound_mono (costBound_add h123456 h7) (by decide)
  exact h1234567

end GaloisGroups.E2E.Primitive.PaperCore.Census
