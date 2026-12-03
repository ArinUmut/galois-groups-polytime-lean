import Mathlib
import GaloisGroups.E2E.Interface.Computable
import GaloisGroups.E2E.Interface.Contracts2
import GaloisGroups.E2E.Core.ContractsWP1
import GaloisGroups.E2E.Core.OrbitRes
import GaloisGroups.E2E.Main.Poly
import GaloisGroups.E2E.Main.GroupOrder
import GaloisGroups.E2E.CameronGalois.Orbitals
import GaloisGroups.E2E.CameronGalois.SLPBuild
import GaloisGroups.E2E.CameronGalois.LabelsH
import GaloisGroups.E2E.CameronGalois.Resolvents
import GaloisGroups.E2E.CameronGalois.CostUtil
import GaloisGroups.E2E.CameronGalois.BranchProg

/-!
# Polynomial-time tools for primitive Galois groups (`GaloisGroups.E2E.Primitive`)

This module provides four computable toolboxes with proved correctness and proved polynomial cost
bounds under `Level0Spec O` and `AnsSizeBound O`:

1. **Polynomial cost composition helpers**: extending `E2E.Main.Poly` and `E2E.Core.CostLib` with
   `PolyB` / `IsPolyB` composition rules, charged loop bounds (`cost_forIn_le_inv`,
   `cost_mapM_polyB`, `cost_foldlM_polyB`), and `stepAll`.
2. **Subgroup and permutation utilities** over `Equiv.Perm (Fin n)`:
   computable `simsReduceP`, stabilizer chain `stabChainP`, membership `memGenP` / `memGenListP`,
   subgroup inclusion `isSubgroupGenP`, equality `eqGenP`, conjugation `conjGensP`, normality test
   `isNormalGenP`, normal closure `normalClosureP`, commutator subgroup `commutatorSubgroupP`,
   derived subgroup `derivedSubgroupP`, solvable residual `solvableResidualP`, solvability test
   `isSolvableGenP`, small-list centralizer `centralizerInListP`, and block-induced permutation
   `induceOnBlocksP`.
3. **Deterministic multilinear separation SLP** (`d ∈ {2, 3, 4}` and general `d`):
   Vandermonde tensor spanning (`vandermonde_tuple_sep`), computable SLP builders
   (`multilinearSumSLP`, `ordered2LinearSumSLP`, `ordered3LinearSumSLP` for `T_+`/`Θ_out`,
   `ordered4LinearSumSLP` for `J_c`), and deterministic separation search `multilinearSepP`.
4. **Symmetrized orbital graph builder, FHS wrapper, and Lemma B block-system builder**:
   `symOrbitalGraphsP`, `cartesianFactorP` / `fhsProductStructureP`, `graphComponentsP`,
   `joinPartitionsP`, generalized `t`-tuple orbital graphs (`t ≤ 3`, `2t ≤ 6` via `tupleOrbFastP`),
   and Lemma B's block-system resolvents with separating symmetric block function
   `θ_B = ∏_{ω ∈ B} (c₁ - θ_{c₀, ω})`.
-/

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open scoped commutatorElement

/-! ## 1. Polynomial cost composition helpers -/

section CostHelpers

theorem polyB_of_isPolyB {g : ℕ → ℕ} (hg : IsPolyB g) (hmono : ∀ X, g X ≤ g (X + 2)) :
    PolyB g := by
  obtain ⟨K, hK⟩ := hg
  exact ⟨K, fun X => (hmono X).trans (hK (X + 2) (by omega))⟩

theorem isPolyB_of_polyB {g : ℕ → ℕ} (hg : PolyB g) : IsPolyB g := by
  obtain ⟨K, hK⟩ := hg
  refine ⟨K * 3 ^ K + 1, fun T hT => ?_⟩
  refine (hK T).trans ?_
  have h1 : T + 2 ≤ 3 * T := by omega
  have hpow : K ≤ K * 3 ^ K + 1 :=
    Nat.le_trans (Nat.le_mul_of_pos_right K (by positivity)) (Nat.le_succ _)
  calc K * (T + 2) ^ K ≤ K * (3 * T) ^ K := Nat.mul_le_mul_left K (Nat.pow_le_pow_left h1 K)
    _ = K * 3 ^ K * T ^ K := by rw [mul_pow]; ring
    _ ≤ (K * 3 ^ K + 1) * T ^ (K * 3 ^ K + 1) :=
      Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right hT hpow)

theorem polyB_cbd {g : ℕ → ℕ} (hg : PolyB g) (K : ℕ) : PolyB fun X => cbd K (g X) :=
  polyB_mul (polyB_const K) (polyB_pow (polyB_add hg (polyB_const 2)) K)

theorem polyB_max {g h : ℕ → ℕ} (hg : PolyB g) (hh : PolyB h) : PolyB fun X => max (g X) (h X) :=
  polyB_mono (polyB_add hg hh) fun _ => Nat.max_le.2 ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩

theorem polyB_sub_const {g : ℕ → ℕ} (hg : PolyB g) (c : ℕ) : PolyB fun X => g X - c :=
  polyB_mono hg fun X => Nat.sub_le (g X) c

theorem polyB_div_const {g : ℕ → ℕ} (hg : PolyB g) (d : ℕ) : PolyB fun X => g X / d :=
  polyB_mono hg fun X => Nat.div_le_self (g X) d

theorem polyB_log2 : PolyB fun X => Nat.log 2 X :=
  polyB_mono polyB_id fun X => (Nat.lt_two_pow_self (n := X)).le |> fun h => by
    exact Nat.log_le_self 2 X

theorem polyB_sqrt : PolyB fun X => Nat.sqrt X :=
  polyB_mono polyB_id fun X => Nat.sqrt_le_self X

theorem polyB_comp_le {g h B : ℕ → ℕ} (hg : PolyB g) (hB : PolyB B) (hle : ∀ X, h X ≤ B X) :
    PolyB fun X => g (h X) := by
  obtain ⟨Kg, hgK⟩ := hg
  refine polyB_mono (polyB_mul (polyB_const Kg) (polyB_pow (polyB_add hB (polyB_const 2)) Kg))
    fun X => ?_
  exact (hgK (h X)).trans (Nat.mul_le_mul_left Kg (Nat.pow_le_pow_left (by have := hle X; omega) Kg))

theorem cost_stepsP_polyB {O : GOracle} (hO : Level0Spec O) {B : ℕ → ℕ} (hB : PolyB B) :
    ∃ K : ℕ, ∀ (X k : ℕ), k ≤ B X → (stepsP k).cost O ≤ K * (X + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨K, hK⟩ := polyB_mul hB (polyB_const (K₀ * 3 ^ K₀))
  refine ⟨K, fun X k hk => ?_⟩
  exact ((cost_stepsP hK₀ k).trans (Nat.mul_le_mul_right _ hk)).trans (hK X)

/-- Linear-time `k` units of bookkeeping (`O(k)` tail-query construction).

Uncharged local steps: none; each unit is one `prim .step` query. -/
def stepsLinP : ℕ → GProg Unit
  | 0 => pure ()
  | k + 1 => Prog.query (.prim .step) fun _ => stepsLinP k

@[simp] theorem run_stepsLinP (O : GOracle) : ∀ k : ℕ, (stepsLinP k).run O = ()
  | 0 => rfl
  | k + 1 => by simp [stepsLinP, run_stepsLinP]

theorem cost_stepsLinP {O : GOracle} {K₀ : ℕ} (hK₀ : ∀ q, O.cost q ≤ K₀ * (q.size + 2) ^ K₀) :
    ∀ k : ℕ, (stepsLinP k).cost O ≤ k * (K₀ * 3 ^ K₀)
  | 0 => by simp [stepsLinP]
  | k + 1 => by
    have ih := cost_stepsLinP hK₀ k
    have hc : O.cost (.prim .step) ≤ K₀ * 3 ^ K₀ := hK₀ (.prim .step)
    simp only [stepsLinP, Prog.cost_query, Nat.succ_mul]
    omega

theorem cost_stepsLinP_polyB {O : GOracle} (hO : Level0Spec O) {B : ℕ → ℕ} (hB : PolyB B) :
    ∃ K : ℕ, ∀ (X k : ℕ), k ≤ B X → (stepsLinP k).cost O ≤ K * (X + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨K, hK⟩ := polyB_mul hB (polyB_const (K₀ * 3 ^ K₀))
  refine ⟨K, fun X k hk => ?_⟩
  exact ((cost_stepsLinP hK₀ k).trans (Nat.mul_le_mul_right _ hk)).trans (hK X)

theorem cost_mapM_polyB {O : GOracle} {α β : Type} {B₁ B₂ : ℕ → ℕ}
    (hB₁ : PolyB B₁) (hB₂ : PolyB B₂) (f : α → GProg β) :
    ∃ K : ℕ, ∀ (X : ℕ) (l : List α), l.length ≤ B₁ X → (∀ x ∈ l, (f x).cost O ≤ B₂ X) →
      (l.mapM f).cost O ≤ K * (X + 2) ^ K := by
  obtain ⟨K, hK⟩ := polyB_mul hB₁ hB₂
  refine ⟨K, fun X l hl hf => ?_⟩
  exact ((Prog.cost_mapM_le O f l hf).trans (Nat.mul_le_mul_right _ hl)).trans (hK X)

theorem cost_mapM_bound {O : GOracle} {α β : Type} {B₁ B₂ : ℕ → ℕ}
    (hB₁ : PolyB B₁) (hB₂ : PolyB B₂) :
    ∃ K : ℕ, ∀ (X : ℕ) (l : List α) (f : α → GProg β),
      l.length ≤ B₁ X → (∀ x ∈ l, (f x).cost O ≤ B₂ X) →
      (l.mapM f).cost O ≤ K * (X + 2) ^ K := by
  obtain ⟨K, hK⟩ := polyB_mul hB₁ hB₂
  refine ⟨K, fun X l f hl hf => ?_⟩
  exact ((Prog.cost_mapM_le O f l hf).trans (Nat.mul_le_mul_right _ hl)).trans (hK X)

theorem cost_foldlM_polyB {O : GOracle} {α β : Type} {B₁ B₂ : ℕ → ℕ}
    (hB₁ : PolyB B₁) (hB₂ : PolyB B₂) :
    ∃ K : ℕ, ∀ (X : ℕ) (Inv : β → Prop) (f : β → α → GProg β) (l : List α) (s : β),
      Inv s → (∀ s, Inv s → ∀ x ∈ l, Inv ((f s x).run O)) →
      l.length ≤ B₁ X → (∀ s, Inv s → ∀ x ∈ l, (f s x).cost O ≤ B₂ X) →
      (l.foldlM f s).cost O ≤ K * (X + 2) ^ K := by
  obtain ⟨K, hK⟩ := polyB_mul hB₁ hB₂
  refine ⟨K, fun X Inv f l s hs hInv hl hf => ?_⟩
  exact ((cost_foldlM_le_inv O Inv f l s hs hInv hf).trans
    (Nat.mul_le_mul_right _ hl)).trans (hK X)

theorem cost_forIn_le_inv (O : GOracle) {α β : Type} {c : ℕ} (Inv : β → Prop)
    (l : List α) (s : β) (f : α → β → GProg (ForInStep β)) (hs : Inv s)
    (hInv : ∀ a ∈ l, ∀ s b, Inv s → (f a s).run O = .yield b → Inv b)
    (hc : ∀ a ∈ l, ∀ s, Inv s → (f a s).cost O ≤ c) :
    (forIn l s f).cost O ≤ l.length * c := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    rw [List.forIn_cons, Prog.cost_bind]
    have h1 := hc a List.mem_cons_self s hs
    simp only [List.length_cons, Nat.succ_mul]
    cases hr : (f a s).run O with
    | done b => simp; omega
    | yield b =>
      have hb := hInv a List.mem_cons_self s b hs hr
      have h2 := ih b hb (fun a' ha' s' b' hs' hr' =>
        hInv a' (List.mem_cons_of_mem a ha') s' b' hs' hr')
        (fun a' ha' s' hs' => hc a' (List.mem_cons_of_mem a ha') s' hs')
      simp only
      omega

/-- Charge one primitive step per element of `l`.

Uncharged local steps: none; each element is charged one `prim .step` query. -/
def stepAll {α : Type} (l : List α) : GProg (List α) :=
  l.mapM fun x => do
    stepP
    pure x

theorem run_stepAll (O : GOracle) {α : Type} (l : List α) : (stepAll l).run O = l := by
  simp [stepAll, Prog.run_mapM]

theorem cost_stepAll (O : GOracle) {α : Type} (l : List α) :
    (stepAll l).cost O = l.length * O.cost (.prim .step) := by
  simp [stepAll, Prog.cost_mapM, cost_stepP]

theorem cost_stepAll_polyB {O : GOracle} (hO : Level0Spec O) {B : ℕ → ℕ} (hB : PolyB B) :
    ∃ K : ℕ, ∀ (X : ℕ) {α : Type} (l : List α), l.length ≤ B X →
      (stepAll l).cost O ≤ K * (X + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨K, hK⟩ := polyB_mul hB (polyB_const (K₀ * 3 ^ K₀))
  refine ⟨K, fun X α l hl => ?_⟩
  rw [cost_stepAll]
  have hc : O.cost (.prim .step) ≤ K₀ * 3 ^ K₀ := hK₀ (.prim .step)
  exact (Nat.mul_le_mul hl hc).trans (hK X)

end CostHelpers

/-! ## 2. Subgroup and permutation utilities over `Equiv.Perm (Fin n)` -/

section PermUtils

variable {n : ℕ}

/-! ### Sims generator reduction -/

/-- Reduce a generator list via Sims' filter to at most `n²` generators of the same subgroup.

Uncharged local steps: those of `simsP` and extracting `tableGens` (`O(n²)` list cells). -/
def simsReduceP (gens : List (Perm (Fin n))) : GProg (List (Perm (Fin n))) := do
  let T ← simsP [] gens
  pure (tableGens T)

theorem run_simsReduceP (O : GOracle) (gens : List (Perm (Fin n))) :
    (simsReduceP gens).run O = tableGens (sims [] gens) := by
  simp [simsReduceP, run_simsP]

theorem simsReduceP_spec (O : GOracle) (gens : List (Perm (Fin n))) :
    genGroup ((simsReduceP gens).run O) = genGroup gens ∧
      ((simsReduceP gens).run O).length ≤ n * n := by
  rw [run_simsReduceP]
  obtain ⟨h1, h2⟩ := sims_spec (n := n) tInv_nil gens
  refine ⟨?_, ?_⟩
  · rw [h2, tableGens_nil, List.append_nil]
  · rw [length_tableGens]; exact length_le_of_tInv h1

theorem cost_simsReduceP_le (O : GOracle) (gens : List (Perm (Fin n))) :
    (simsReduceP gens).cost O ≤
      gens.length * ((n + 1) * (n * n * O.cost (.prim .step) + O.cost (.prim .step))) := by
  simp only [simsReduceP, Prog.cost_bind, Prog.cost_pure', add_zero]
  exact cost_simsP_le O tInv_nil gens

theorem cost_simsReduceP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) (gens : List (Perm (Fin n))),
      (simsReduceP gens).cost O ≤ K * (n + gens.length + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hc : O.cost (.prim .step) ≤ K₀ * 3 ^ K₀ := hK₀ (.prim .step)
  refine ⟨2 * (K₀ * 3 ^ K₀) + 4, fun n gens => ?_⟩
  refine (cost_simsReduceP_le O gens).trans ?_
  set N := n + gens.length + 2
  have hN1 : 1 ≤ N := by omega
  have h1 : gens.length ≤ N := by omega
  have h2 : n + 1 ≤ N := by omega
  have h3 : n * n * O.cost (.prim .step) + O.cost (.prim .step) ≤ N * N * (K₀ * 3 ^ K₀) := by
    have ha : n * n + 1 ≤ N * N := by nlinarith
    calc n * n * O.cost (.prim .step) + O.cost (.prim .step)
        = (n * n + 1) * O.cost (.prim .step) := by ring
      _ ≤ N * N * (K₀ * 3 ^ K₀) := Nat.mul_le_mul ha hc
  calc gens.length * ((n + 1) * (n * n * O.cost (.prim .step) + O.cost (.prim .step)))
      ≤ N * (N * (N * N * (K₀ * 3 ^ K₀))) := Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
    _ = (K₀ * 3 ^ K₀) * N ^ 4 := by ring
    _ ≤ (2 * (K₀ * 3 ^ K₀) + 4) * N ^ (2 * (K₀ * 3 ^ K₀) + 4) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hN1 (by omega))

/-! ### Stabilizer chain and computable membership `memGenP` -/

/-- A stabilizer chain along `Fin n`: pairs `(b, L)` where `L` is an orbit list of `b` with
transversals. -/
abbrev StabChain (n : ℕ) : Type := List (Fin n × OrbList n)

/-- One step building the stabilizer chain on state `(S, revChain)`. -/
def chainStep (st : List (Perm (Fin n)) × StabChain n) (b : Fin n) :
    List (Perm (Fin n)) × StabChain n :=
  let L := orbit st.1 b
  (tableGens (sims [] (schreierGens st.1 L)), (b, L) :: st.2)

/-- Pure construction of a stabilizer chain for `⟨gens⟩` along `0, 1, …, n - 1`. -/
def stabChain (n : ℕ) (gens : List (Perm (Fin n))) : StabChain n :=
  ((List.finRange n).foldl chainStep (tableGens (sims [] gens), [])).2.reverse

/-- One step building the stabilizer chain as a program.

Uncharged local steps: those of `orbitP` and `simsP`, plus `schreierGens` (`O(|S| · |L| · n)`
operations on permutations, each sifted at cost `≥ 1`). -/
def chainStepP (st : List (Perm (Fin n)) × StabChain n) (b : Fin n) :
    GProg (List (Perm (Fin n)) × StabChain n) := do
  let L ← orbitP st.1 b
  let T ← simsP [] (schreierGens st.1 L)
  pure (tableGens T, (b, L) :: st.2)

theorem run_chainStepP (O : GOracle) (st : List (Perm (Fin n)) × StabChain n) (b : Fin n) :
    (chainStepP st b).run O = chainStep st b := by
  simp only [chainStepP, chainStep, Prog.run_bind, run_orbitP, run_simsP, Prog.run_pure']

/-- Build a stabilizer chain for `⟨gens⟩` along `0, 1, …, n - 1`.

Uncharged local steps: those of `simsP` and `chainStepP`, plus reversing the list of length `n`. -/
def stabChainP (n : ℕ) (gens : List (Perm (Fin n))) : GProg (StabChain n) := do
  let T ← simsP [] gens
  let st ← (List.finRange n).foldlM chainStepP (tableGens T, [])
  pure st.2.reverse

theorem run_stabChainP (O : GOracle) (n : ℕ) (gens : List (Perm (Fin n))) :
    (stabChainP n gens).run O = stabChain n gens := by
  simp only [stabChainP, stabChain, Prog.run_bind, run_simsP, run_foldlM, run_chainStepP,
    Prog.run_pure']

/-- Invariant for a valid stabilizer chain covering the base points in `rem`. -/
def ChainInv (H : Subgroup (Perm (Fin n))) : List (Fin n) → StabChain n → Prop
  | [], [] => H = ⊥
  | [], _ :: _ => False
  | _ :: _, [] => False
  | b :: rem, (b', L) :: rest =>
    b' = b ∧ ∃ S : List (Perm (Fin n)), genGroup S = H ∧
      OValid S b L ∧ OClosed S L ∧ [(b, 1)] <+: L ∧ (orbKeys L).Nodup ∧
      ChainInv (H ⊓ MulAction.stabilizer (Perm (Fin n)) b) rem rest

theorem foldl_chainStep_inv (rem : List (Fin n)) (S : List (Perm (Fin n)))
    (acc : StabChain n) (done : List (Fin n))
    (hd : ∀ g ∈ genGroup S, ∀ x ∈ done, g x = x)
    (hcov : ∀ x : Fin n, x ∈ done ∨ x ∈ rem) :
    let res := rem.foldl chainStep (S, acc)
    ∃ tail : StabChain n, res.2.reverse = acc.reverse ++ tail ∧
      ChainInv (genGroup S) rem tail := by
  induction rem generalizing S acc done with
  | nil =>
    refine ⟨[], by simp, ?_⟩
    rw [ChainInv, eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_bot]
    exact Equiv.Perm.ext fun x => hd g hg x ((hcov x).resolve_right List.not_mem_nil)
  | cons b rem ih =>
    have hv := oValid_orbit S b
    have hc := orbit_closed S b
    have hb := prefix_orbit S b
    have hnd := nodup_orbit S b
    set L := orbit S b
    set S' := tableGens (sims [] (schreierGens S L))
    have hS' : genGroup S' = genGroup S ⊓ MulAction.stabilizer (Perm (Fin n)) b := by
      change genGroup (tableGens (sims [] (schreierGens S L))) = _
      rw [(sims_spec tInv_nil _).2, tableGens_nil, List.append_nil,
        genGroup_schreierGens hv hc hb]
    have hd' : ∀ g ∈ genGroup S', ∀ x ∈ b :: done, g x = x := by
      intro g hg x hx
      rw [hS', Subgroup.mem_inf, MulAction.mem_stabilizer_iff, Perm.smul_def] at hg
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hg.2
      · exact hd g hg.1 x hx
    have hcov' : ∀ x : Fin n, x ∈ b :: done ∨ x ∈ rem := fun x => by
      rcases hcov x with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.1 h with rfl | h
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h
    obtain ⟨tail, hrev, hinv⟩ := ih S' ((b, L) :: acc) (b :: done) hd' hcov'
    refine ⟨(b, L) :: tail, ?_, ?_⟩
    · simp only [List.foldl_cons]
      change ((rem.foldl chainStep (S', (b, L) :: acc)).2).reverse = _
      rw [hrev, List.reverse_cons, List.append_assoc, List.singleton_append]
    · exact ⟨rfl, S, rfl, hv, hc, hb, hnd, hS' ▸ hinv⟩

theorem stabChain_spec (n : ℕ) (gens : List (Perm (Fin n))) :
    ChainInv (genGroup gens) (List.finRange n) (stabChain n gens) := by
  have hs := (sims_spec (n := n) tInv_nil gens).2
  rw [tableGens_nil, List.append_nil] at hs
  obtain ⟨tail, hrev, hinv⟩ := foldl_chainStep_inv (List.finRange n)
    (tableGens (sims [] gens)) [] [] (fun _ _ _ h => absurd h List.not_mem_nil)
    (fun x => Or.inr (List.mem_finRange x))
  rw [hs] at hinv
  unfold stabChain
  simpa [hrev] using hinv

theorem chainInv_length_le {H : Subgroup (Perm (Fin n))} {rem : List (Fin n)}
    {chain : StabChain n} (h : ChainInv H rem chain) :
    chain.length = rem.length ∧ ∀ p ∈ chain, p.2.length ≤ n := by
  induction rem generalizing H chain with
  | nil =>
    cases chain with
    | nil => simp
    | cons _ _ => exact False.elim h
  | cons b rem ih =>
    cases chain with
    | nil => exact False.elim h
    | cons p rest =>
      obtain ⟨rfl, S, -, hv, -, -, hnd, hrest⟩ := h
      obtain ⟨hlen, hlenL⟩ := ih hrest
      refine ⟨by simp [hlen], fun q hq => ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact length_le_of_nodup hnd
      · exact hlenL q hq

/-- Test membership of `g` in the group represented by `chain` by sifting along the chain. -/
def memChain : StabChain n → Perm (Fin n) → Bool
  | [], g => (firstMoved g).isNone
  | (b, L) :: rest, g =>
    match L.find? fun e => decide (e.1 = g b) with
    | none => false
    | some e => memChain rest (normPerm (e.2⁻¹ * g))

/-- Test membership of `g` in the group represented by `chain`, charged one primitive step per
orbit entry inspected.

Uncharged local steps:
* `normPerm (e.2⁻¹ * g)`: `O(n)` permutation inversion and composition per level;
* `firstMoved g` at the end: `O(n)` applications of `g`. -/
def memChainP : StabChain n → Perm (Fin n) → GProg Bool
  | [], g => do
    stepP
    pure (firstMoved g).isNone
  | (b, L) :: rest, g => do
    let r ← findP L fun e => decide (e.1 = g b)
    match r with
    | none => pure false
    | some e => memChainP rest (normPerm (e.2⁻¹ * g))

theorem run_memChainP (O : GOracle) (chain : StabChain n) (g : Perm (Fin n)) :
    (memChainP chain g).run O = memChain chain g := by
  induction chain generalizing g with
  | nil => simp [memChainP, memChain]
  | cons p rest ih =>
    rcases p with ⟨b, L⟩
    simp only [memChainP, memChain, Prog.run_bind, run_findP]
    cases L.find? fun e => decide (e.1 = g b) with
    | none => rfl
    | some e => exact ih _

theorem cost_memChainP_le (O : GOracle) (chain : StabChain n) (g : Perm (Fin n))
    (hL : ∀ p ∈ chain, p.2.length ≤ n) :
    (memChainP chain g).cost O ≤ (chain.length * n + 1) * O.cost (.prim .step) := by
  induction chain generalizing g with
  | nil => simp [memChainP, cost_stepP]
  | cons p rest ih =>
    rcases p with ⟨b, L⟩
    simp only [memChainP, Prog.cost_bind, List.length_cons]
    have hfp := cost_findP_le O L fun e => decide (e.1 = g b)
    have hLb : L.length ≤ n := hL (b, L) List.mem_cons_self
    have hrest : ∀ q ∈ rest, q.2.length ≤ n := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    cases (findP L fun e => decide (e.1 = g b)).run O with
    | none =>
      simp only [Prog.cost_pure', add_zero]
      calc (findP L fun e => decide (e.1 = g b)).cost O ≤ L.length * O.cost (.prim .step) := hfp
        _ ≤ n * O.cost (.prim .step) := Nat.mul_le_mul_right _ hLb
        _ ≤ ((rest.length + 1) * n + 1) * O.cost (.prim .step) := by
          apply Nat.mul_le_mul_right; nlinarith
    | some e =>
      have hih := ih (normPerm (e.2⁻¹ * g)) hrest
      calc (findP L fun e => decide (e.1 = g b)).cost O +
            (memChainP rest (normPerm (e.2⁻¹ * g))).cost O
          ≤ L.length * O.cost (.prim .step) + (rest.length * n + 1) * O.cost (.prim .step) :=
            Nat.add_le_add hfp hih
        _ ≤ n * O.cost (.prim .step) + (rest.length * n + 1) * O.cost (.prim .step) := by
            gcongr
        _ = ((rest.length + 1) * n + 1) * O.cost (.prim .step) := by ring

theorem memChain_iff {H : Subgroup (Perm (Fin n))} {rem : List (Fin n)} {chain : StabChain n}
    (h : ChainInv H rem chain) (g : Perm (Fin n)) : memChain chain g = true ↔ g ∈ H := by
  induction rem generalizing H chain g with
  | nil =>
    cases chain with
    | nil =>
      rw [ChainInv] at h
      subst h
      simp only [memChain, Option.isNone_iff_eq_none, firstMoved_eq_none, Subgroup.mem_bot]
    | cons _ _ => exact False.elim h
  | cons b rem ih =>
    cases chain with
    | nil => exact False.elim h
    | cons p rest =>
      rcases p with ⟨b', L⟩
      rcases h with ⟨rfl, S, rfl, hv, hc, hb, -, hrest⟩
      simp only [memChain]
      cases hf : L.find? fun e => decide (e.1 = g b') with
      | none =>
        simp only [Bool.false_eq_true, false_iff]
        intro hg
        have hmem : g b' ∈ orbKeys L := (mem_orbKeys_iff hv hc hb (g b')).2 ⟨g, hg, rfl⟩
        obtain ⟨e, he, hex⟩ := mem_orbKeys.1 hmem
        have := List.find?_eq_none.1 hf e he
        simp [hex] at this
      | some e =>
        have he := List.mem_of_find?_eq_some hf
        have heb : e.1 = g b' := by simpa using List.find?_some hf
        obtain ⟨heS, heval⟩ := hv e he
        have hfix : (e.2⁻¹ * g) b' = b' := by
          rw [Perm.mul_apply, Perm.inv_eq_iff_eq, heval, heb]
        rw [ih hrest, normPerm_eq, Subgroup.mem_inf, MulAction.mem_stabilizer_iff, Perm.smul_def,
          and_iff_left hfix]
        constructor
        · intro hg'
          have : g = e.2 * (e.2⁻¹ * g) := by group
          rw [this]
          exact Subgroup.mul_mem _ heS hg'
        · intro hg
          exact Subgroup.mul_mem _ (Subgroup.inv_mem _ heS) hg

/-- Computable membership test `g ∈ ⟨gens⟩` via Schreier–Sims stabilizer chain.

Uncharged local steps: those of `stabChainP` and `memChainP`. -/
def memGenP (n : ℕ) (gens : List (Perm (Fin n))) (g : Perm (Fin n)) : GProg Bool := do
  let chain ← stabChainP n gens
  memChainP chain g

theorem memGenP_spec (O : GOracle) (n : ℕ) (gens : List (Perm (Fin n))) (g : Perm (Fin n)) :
    (memGenP n gens g).run O = true ↔ g ∈ genGroup gens := by
  simp only [memGenP, Prog.run_bind, run_stabChainP, run_memChainP]
  exact memChain_iff (stabChain_spec n gens) g

theorem cost_stabChainP_le (O : GOracle) (n : ℕ) (gens : List (Perm (Fin n))) :
    (stabChainP n gens).cost O ≤
      gens.length * ((n + 1) * (n * n * O.cost (.prim .step) + O.cost (.prim .step))) +
        n * (n * (n * (n * n) * O.cost (.prim .step)) +
          n * n * n * ((n + 1) * (n * n * O.cost (.prim .step) + O.cost (.prim .step)))) := by
  simp only [stabChainP, Prog.cost_bind, run_simsP, Prog.cost_pure', Nat.add_zero]
  refine Nat.add_le_add (cost_simsP_le O tInv_nil gens) ?_
  have h0 : (tableGens (sims [] gens)).length ≤ n * n := by
    rw [length_tableGens]
    exact length_le_of_tInv (sims_spec tInv_nil gens).1
  have hInv : ∀ st : List (Perm (Fin n)) × StabChain n, st.1.length ≤ n * n →
      ∀ b ∈ List.finRange n, ((chainStepP st b).run O).1.length ≤ n * n := by
    intro st _ b _
    rw [run_chainStepP]
    change (tableGens (sims [] _)).length ≤ n * n
    rw [length_tableGens]
    exact length_le_of_tInv (sims_spec tInv_nil _).1
  have hc : ∀ st : List (Perm (Fin n)) × StabChain n, st.1.length ≤ n * n →
      ∀ b ∈ List.finRange n, (chainStepP st b).cost O ≤
        n * (n * (n * n) * O.cost (.prim .step)) +
          n * n * n * ((n + 1) * (n * n * O.cost (.prim .step) + O.cost (.prim .step))) := by
    intro st hS b _
    simp only [chainStepP, Prog.cost_bind, run_orbitP, Prog.cost_pure', Nat.add_zero]
    have h1 := cost_orbitP_le O st.1 b
    have h2 := cost_simsP_le O tInv_nil (schreierGens st.1 (orbit st.1 b))
    rw [length_schreierGens] at h2
    have hL := length_orbit_le st.1 b
    refine (Nat.add_le_add h1 h2).trans ?_
    gcongr
  have key := cost_foldlM_le_inv O
    (c := n * (n * (n * n) * O.cost (.prim .step)) +
      n * n * n * ((n + 1) * (n * n * O.cost (.prim .step) + O.cost (.prim .step))))
    (fun st : List (Perm (Fin n)) × StabChain n => st.1.length ≤ n * n) chainStepP
    (List.finRange n) (tableGens (sims [] gens), []) h0 hInv hc
  rwa [List.length_finRange] at key

theorem cost_stabChainP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) (gens : List (Perm (Fin n))),
      (stabChainP n gens).cost O ≤ K * (n + gens.length + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hc : O.cost (.prim .step) ≤ K₀ * 3 ^ K₀ := hK₀ (.prim .step)
  refine ⟨3 * (K₀ * 3 ^ K₀) + 7, fun n gens => ?_⟩
  refine (cost_stabChainP_le O n gens).trans ?_
  set N := n + gens.length + 2
  set c := O.cost (.prim .step)
  have hN1 : 1 ≤ N := by omega
  have hn : n ≤ N := by omega
  have hm : gens.length ≤ N := by omega
  have hn1 : n + 1 ≤ N := by omega
  have hA : n * n * c + c ≤ N * N * c := by
    have : n * n + 1 ≤ N * N := by nlinarith
    calc n * n * c + c = (n * n + 1) * c := by ring
      _ ≤ N * N * c := Nat.mul_le_mul_right _ this
  calc _ ≤ N * (N * (N * N * c)) +
        N * (N * (N * (N * N) * c) + N * N * N * (N * (N * N * c))) := by gcongr
    _ = (N ^ 4 + N ^ 5 + N ^ 7) * c := by ring
    _ ≤ (N ^ 7 + N ^ 7 + N ^ 7) * c := by
        have h4 : N ^ 4 ≤ N ^ 7 := Nat.pow_le_pow_right hN1 (by norm_num)
        have h5 : N ^ 5 ≤ N ^ 7 := Nat.pow_le_pow_right hN1 (by norm_num)
        exact Nat.mul_le_mul_right _ (by omega)
    _ = 3 * c * N ^ 7 := by ring
    _ ≤ (3 * (K₀ * 3 ^ K₀) + 7) * N ^ (3 * (K₀ * 3 ^ K₀) + 7) := by
        apply Nat.mul_le_mul
        · omega
        · exact Nat.pow_le_pow_right hN1 (by omega)

theorem cost_memGenP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) (gens : List (Perm (Fin n))) (g : Perm (Fin n)),
      (memGenP n gens g).cost O ≤ K * (n + gens.length + 2) ^ K := by
  obtain ⟨Ks, hKs⟩ := cost_stabChainP hO
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hc : O.cost (.prim .step) ≤ K₀ * 3 ^ K₀ := hK₀ (.prim .step)
  refine ⟨Ks + (K₀ * 3 ^ K₀) + 2, fun n gens g => ?_⟩
  simp only [memGenP, Prog.cost_bind, run_stabChainP]
  obtain ⟨hlen, hL⟩ := chainInv_length_le (stabChain_spec n gens)
  rw [List.length_finRange] at hlen
  have h1 := hKs n gens
  have h2 := (cost_memChainP_le O (stabChain n gens) g hL).trans
    (Nat.mul_le_mul (by rw [hlen]) hc)
  set N := n + gens.length + 2
  have hN1 : 1 ≤ N := by omega
  have hN2 : n * n + 1 ≤ N ^ 2 := by
    have : n + 1 ≤ N := by omega
    nlinarith
  have h2' : (memChainP (stabChain n gens) g).cost O ≤ (K₀ * 3 ^ K₀) * N ^ 2 :=
    h2.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hN2)
  have hK : Ks + (K₀ * 3 ^ K₀) + 2 ≥ max Ks 2 := by omega
  have e1 : Ks * N ^ Ks ≤ Ks * N ^ (Ks + (K₀ * 3 ^ K₀) + 2) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by omega))
  have e2 : (K₀ * 3 ^ K₀) * N ^ 2 ≤ (K₀ * 3 ^ K₀) * N ^ (Ks + (K₀ * 3 ^ K₀) + 2) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by omega))
  have hsum : (Ks + (K₀ * 3 ^ K₀) + 2) * N ^ (Ks + (K₀ * 3 ^ K₀) + 2) =
      Ks * N ^ (Ks + (K₀ * 3 ^ K₀) + 2) + (K₀ * 3 ^ K₀) * N ^ (Ks + (K₀ * 3 ^ K₀) + 2) +
        2 * N ^ (Ks + (K₀ * 3 ^ K₀) + 2) := by ring
  omega

/-- Test whether every element of `targets` lies in `⟨gens⟩` using a single stabilizer chain.

Uncharged local steps: those of `stabChainP` and `memChainP`, plus Boolean conjunction per target. -/
def memGenListP (n : ℕ) (gens targets : List (Perm (Fin n))) : GProg Bool := do
  let chain ← stabChainP n gens
  targets.foldlM (fun acc t =>
    if acc then memChainP chain t else pure false) true

theorem memGenListP_spec (O : GOracle) (n : ℕ) (gens targets : List (Perm (Fin n))) :
    (memGenListP n gens targets).run O = true ↔ ∀ t ∈ targets, t ∈ genGroup gens := by
  simp only [memGenListP, Prog.run_bind, run_stabChainP, run_foldlM]
  let chain := stabChain n gens
  have key : ∀ (l : List (Perm (Fin n))) (acc : Bool),
      l.foldl (fun acc t => (if acc then memChainP chain t else pure false).run O) acc = true ↔
        acc = true ∧ ∀ t ∈ l, t ∈ genGroup gens := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons t l ih =>
      intro acc
      rw [List.foldl_cons, ih]
      cases acc
      · simp
      · dsimp only [chain]
        simp only [↓reduceIte, run_memChainP, memChain_iff (stabChain_spec n gens),
          true_and, List.mem_cons, forall_eq_or_imp]
  simpa using key targets true

theorem cost_memGenListP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) (gens targets : List (Perm (Fin n))),
      (memGenListP n gens targets).cost O ≤ K * (n + gens.length + targets.length + 2) ^ K := by
  obtain ⟨Ks, hKs⟩ := cost_stabChainP hO
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hc : O.cost (.prim .step) ≤ K₀ * 3 ^ K₀ := hK₀ (.prim .step)
  refine ⟨Ks + (K₀ * 3 ^ K₀) + 3, fun n gens targets => ?_⟩
  simp only [memGenListP, Prog.cost_bind, run_stabChainP]
  obtain ⟨hlen, hL⟩ := chainInv_length_le (stabChain_spec n gens)
  rw [List.length_finRange] at hlen
  set N := n + gens.length + targets.length + 2
  have hN1 : 1 ≤ N := by omega
  have h1 : (stabChainP n gens).cost O ≤ Ks * N ^ Ks :=
    (hKs n gens).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have h2 : (targets.foldlM (fun (acc : Bool) t =>
      if acc = true then memChainP (stabChain n gens) t else pure false) true).cost O ≤
        targets.length * ((n * n + 1) * (K₀ * 3 ^ K₀)) := by
    refine Prog.cost_foldlM_le (β := Bool) O (fun acc t =>
        if acc = true then memChainP (stabChain n gens) t else pure false) targets true
      fun acc t _ => ?_
    cases acc
    · simp
    · simp only [↓reduceIte]
      exact (cost_memChainP_le O (stabChain n gens) t hL).trans
        (Nat.mul_le_mul (by rw [hlen]) hc)
  have h2' : targets.length * ((n * n + 1) * (K₀ * 3 ^ K₀)) ≤ (K₀ * 3 ^ K₀) * N ^ 3 := by
    have ht : targets.length ≤ N := by omega
    have hnn : n * n + 1 ≤ N * N := by
      have : n + 1 ≤ N := by omega
      nlinarith
    calc targets.length * ((n * n + 1) * (K₀ * 3 ^ K₀))
        ≤ N * (N * N * (K₀ * 3 ^ K₀)) := Nat.mul_le_mul ht (Nat.mul_le_mul hnn le_rfl)
      _ = (K₀ * 3 ^ K₀) * N ^ 3 := by ring
  have hK : Ks + (K₀ * 3 ^ K₀) + 3 ≥ max Ks 3 := by omega
  have e1 : Ks * N ^ Ks ≤ Ks * N ^ (Ks + (K₀ * 3 ^ K₀) + 3) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by omega))
  have e2 : (K₀ * 3 ^ K₀) * N ^ 3 ≤ (K₀ * 3 ^ K₀) * N ^ (Ks + (K₀ * 3 ^ K₀) + 3) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by omega))
  have hsum : (Ks + (K₀ * 3 ^ K₀) + 3) * N ^ (Ks + (K₀ * 3 ^ K₀) + 3) =
      Ks * N ^ (Ks + (K₀ * 3 ^ K₀) + 3) + (K₀ * 3 ^ K₀) * N ^ (Ks + (K₀ * 3 ^ K₀) + 3) +
        3 * N ^ (Ks + (K₀ * 3 ^ K₀) + 3) := by ring
  omega

/-! ### Subgroup inclusion, equality, conjugation, normality -/

/-- Test `⟨hGens⟩ ≤ ⟨gGens⟩` computably.

Uncharged local steps: those of `memGenListP`. -/
def isSubgroupGenP (n : ℕ) (hGens gGens : List (Perm (Fin n))) : GProg Bool :=
  memGenListP n gGens hGens

theorem isSubgroupGenP_spec (O : GOracle) (n : ℕ) (hGens gGens : List (Perm (Fin n))) :
    (isSubgroupGenP n hGens gGens).run O = true ↔ genGroup hGens ≤ genGroup gGens := by
  rw [isSubgroupGenP, memGenListP_spec, genGroup_le_iff]

theorem cost_isSubgroupGenP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) (hGens gGens : List (Perm (Fin n))),
      (isSubgroupGenP n hGens gGens).cost O ≤ K * (n + hGens.length + gGens.length + 2) ^ K := by
  obtain ⟨K, hK⟩ := cost_memGenListP hO
  refine ⟨K, fun n hGens gGens => (hK n gGens hGens).trans ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

/-- Test `⟨gens₁⟩ = ⟨gens₂⟩` computably.

Uncharged local steps: Boolean conjunction and those of `isSubgroupGenP`. -/
def eqGenP (n : ℕ) (gens₁ gens₂ : List (Perm (Fin n))) : GProg Bool := do
  let b₁ ← isSubgroupGenP n gens₁ gens₂
  if b₁ then isSubgroupGenP n gens₂ gens₁ else pure false

theorem eqGenP_spec (O : GOracle) (n : ℕ) (gens₁ gens₂ : List (Perm (Fin n))) :
    (eqGenP n gens₁ gens₂).run O = true ↔ genGroup gens₁ = genGroup gens₂ := by
  simp only [eqGenP, Prog.run_bind]
  cases h : (isSubgroupGenP n gens₁ gens₂).run O
  · simp only [Bool.false_eq_true, ↓reduceIte, Prog.run_pure', false_iff]
    intro heq
    have := (isSubgroupGenP_spec O n gens₁ gens₂).2 (le_of_eq heq)
    rw [this] at h
    exact Bool.false_ne_true h.symm
  · simp only [↓reduceIte, isSubgroupGenP_spec]
    rw [isSubgroupGenP_spec] at h
    exact ⟨fun h2 => le_antisymm h h2, fun heq => le_of_eq heq.symm⟩

theorem cost_eqGenP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) (gens₁ gens₂ : List (Perm (Fin n))),
      (eqGenP n gens₁ gens₂).cost O ≤ K * (n + gens₁.length + gens₂.length + 2) ^ K := by
  obtain ⟨K, hK⟩ := cost_isSubgroupGenP hO
  refine ⟨2 * K, fun n gens₁ gens₂ => ?_⟩
  simp only [eqGenP, Prog.cost_bind]
  have h1 := hK n gens₁ gens₂
  have h2 : (if (isSubgroupGenP n gens₁ gens₂).run O = true then isSubgroupGenP n gens₂ gens₁
      else pure false).cost O ≤ K * (n + gens₁.length + gens₂.length + 2) ^ K := by
    split_ifs
    · exact (hK n gens₂ gens₁).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    · simp
  set N := n + gens₁.length + gens₂.length + 2
  have hN1 : 1 ≤ N := by omega
  calc (isSubgroupGenP n gens₁ gens₂).cost O + _ ≤ K * N ^ K + K * N ^ K := Nat.add_le_add h1 h2
    _ = 2 * K * N ^ K := by ring
    _ ≤ 2 * K * N ^ (2 * K) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by omega))

/-- Conjugate a generator list by `t`: `g ↦ t * g * t⁻¹` (equal to `Equiv.permCongr t g`),
table-normalized.

Uncharged local steps: `O(|gens| · n)` permutation inversions, compositions, and normalizations,
charged by `stepsP gens.length`. -/
def conjGensP (n : ℕ) (t : Perm (Fin n)) (gens : List (Perm (Fin n))) :
    GProg (List (Perm (Fin n))) :=
  gens.mapM fun g => do
    stepP
    pure (normPerm (t * g * t⁻¹))

theorem permCongr_eq_conj (t g : Perm (Fin n)) :
    Equiv.permCongr t g = t * g * t⁻¹ := by
  ext x
  simp

theorem conjGensP_spec (O : GOracle) (n : ℕ) (t : Perm (Fin n)) (gens : List (Perm (Fin n))) :
    genGroup ((conjGensP n t gens).run O) =
      (genGroup gens).map (Equiv.permCongrHom t).toMonoidHom := by
  have hrun : (conjGensP n t gens).run O = gens.map fun g => t * g * t⁻¹ := by
    simp [conjGensP, Prog.run_mapM]
  rw [hrun]
  unfold genGroup
  rw [MonoidHom.map_closure]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map, MulEquiv.coe_toMonoidHom,
    Equiv.permCongrHom_coe, permCongr_eq_conj]

theorem cost_conjGensP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) (t : Perm (Fin n)) (gens : List (Perm (Fin n))),
      (conjGensP n t gens).cost O ≤ K * (n + gens.length + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hc : O.cost (.prim .step) ≤ K₀ * 3 ^ K₀ := hK₀ (.prim .step)
  refine ⟨K₀ * 3 ^ K₀ + 1, fun n t gens => ?_⟩
  have hle : (conjGensP n t gens).cost O ≤ gens.length * O.cost (.prim .step) := by
    unfold conjGensP
    refine Prog.cost_mapM_le O _ _ fun g _ => by simp [cost_stepP]
  set N := n + gens.length + 2
  have hN1 : 1 ≤ N := by omega
  calc (conjGensP n t gens).cost O ≤ gens.length * (K₀ * 3 ^ K₀) :=
        hle.trans (Nat.mul_le_mul_left _ hc)
    _ ≤ N * (K₀ * 3 ^ K₀) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ (K₀ * 3 ^ K₀ + 1) * N ^ (K₀ * 3 ^ K₀ + 1) := by
        rw [mul_comm]
        have hp : N ≤ N ^ (K₀ * 3 ^ K₀ + 1) := by
          simpa using Nat.pow_le_pow_right hN1 (by omega : 1 ≤ K₀ * 3 ^ K₀ + 1)
        exact Nat.mul_le_mul (by omega) hp

/-- Candidate conjugates `a * h * a⁻¹` and `a⁻¹ * h * a` for testing normality. -/
def normConjCands (hGens aGens : List (Perm (Fin n))) : List (Perm (Fin n)) :=
  aGens.flatMap fun a => hGens.flatMap fun h => [normPerm (a * h * a⁻¹), normPerm (a⁻¹ * h * a)]

theorem length_normConjCands (hGens aGens : List (Perm (Fin n))) :
    (normConjCands hGens aGens).length = 2 * aGens.length * hGens.length := by
  unfold normConjCands
  induction aGens with
  | nil => simp
  | cons a aGens ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]
    have hflat : ∀ (f : Perm (Fin n) → List (Perm (Fin n))),
        (∀ x, (f x).length = 2) → (hGens.flatMap f).length = 2 * hGens.length := by
      clear ih
      intro f hf
      induction hGens with
      | nil => simp
      | cons h hGens ihh =>
        simp only [List.flatMap_cons, List.length_append, hf h, ihh, List.length_cons]
        ring
    rw [hflat _ (fun _ => rfl)]
    ring

/-- Test whether `⟨aGens⟩` normalizes `⟨hGens⟩` (`∀ a ∈ ⟨aGens⟩, ∀ h ∈ ⟨hGens⟩, a * h * a⁻¹ ∈ ⟨hGens⟩`).

Uncharged local steps: building `normConjCands` (`2 · |aGens| · |hGens|` conjugations of
permutations of `Fin n`, charged by `stepsP (2 · |aGens| · |hGens|)`) and those of `memGenListP`. -/
def isNormalGenP (n : ℕ) (hGens aGens : List (Perm (Fin n))) : GProg Bool := do
  let cands := normConjCands hGens aGens
  stepsP cands.length
  memGenListP n hGens cands

theorem mem_normConjCands {hGens aGens : List (Perm (Fin n))} {x : Perm (Fin n)} :
    x ∈ normConjCands hGens aGens ↔
      ∃ a ∈ aGens, ∃ h ∈ hGens, x = a * h * a⁻¹ ∨ x = a⁻¹ * h * a := by
  simp only [normConjCands, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    normPerm_eq]

theorem isNormalGenP_spec (O : GOracle) (n : ℕ) (hGens aGens : List (Perm (Fin n))) :
    (isNormalGenP n hGens aGens).run O = true ↔
      ∀ a ∈ genGroup aGens, ∀ h ∈ genGroup hGens, a * h * a⁻¹ ∈ genGroup hGens := by
  simp only [isNormalGenP, Prog.run_bind, memGenListP_spec]
  constructor
  · intro hcand a ha
    have hconj : ∀ a ∈ genGroup aGens,
        (∀ h ∈ genGroup hGens, a * h * a⁻¹ ∈ genGroup hGens) ∧
        (∀ h ∈ genGroup hGens, a⁻¹ * h * a ∈ genGroup hGens) := by
      intro x hx
      unfold genGroup at hx
      induction hx using Subgroup.closure_induction with
      | mem a ha =>
        have hstep : ∀ (u : Perm (Fin n)),
            (∀ h ∈ hGens, u * h * u⁻¹ ∈ genGroup hGens) →
            ∀ h ∈ genGroup hGens, u * h * u⁻¹ ∈ genGroup hGens := by
          intro u hu h hh
          unfold genGroup at hh
          induction hh using Subgroup.closure_induction with
          | mem h hh => exact hu h hh
          | one => simp
          | mul h₁ h₂ _ _ ih₁ ih₂ =>
            have e : u * (h₁ * h₂) * u⁻¹ = (u * h₁ * u⁻¹) * (u * h₂ * u⁻¹) := by group
            rw [e]; exact (genGroup hGens).mul_mem ih₁ ih₂
          | inv h _ ih =>
            have e : u * h⁻¹ * u⁻¹ = (u * h * u⁻¹)⁻¹ := by group
            rw [e]; exact (genGroup hGens).inv_mem ih
        refine ⟨hstep a (fun h hh => hcand _ (mem_normConjCands.2 ⟨a, ha, h, hh, Or.inl rfl⟩)),
          hstep a⁻¹ (fun h hh => ?_)⟩
        simpa using hcand _ (mem_normConjCands.2 ⟨a, ha, h, hh, Or.inr rfl⟩)
      | one => constructor <;> intro h hh <;> simpa using hh
      | mul x y _ _ ihx ihy =>
        refine ⟨fun h hh => ?_, fun h hh => ?_⟩
        · have e : x * y * h * (x * y)⁻¹ = x * (y * h * y⁻¹) * x⁻¹ := by group
          rw [e]; exact ihx.1 _ (ihy.1 _ hh)
        · have e : (x * y)⁻¹ * h * (x * y) = y⁻¹ * (x⁻¹ * h * x) * y := by group
          rw [e]; exact ihy.2 _ (ihx.2 _ hh)
      | inv x _ ihx =>
        refine ⟨fun h hh => ?_, fun h hh => ?_⟩
        · exact ihx.2 h hh
        · simpa using ihx.1 h hh
    exact (hconj a ha).1
  · intro hnorm x hx
    obtain ⟨a, ha, h, hh, rfl | rfl⟩ := mem_normConjCands.1 hx
    · exact hnorm a (mem_genGroup_of_mem ha) h (mem_genGroup_of_mem hh)
    · have := hnorm a⁻¹ ((genGroup aGens).inv_mem (mem_genGroup_of_mem ha)) h (mem_genGroup_of_mem hh)
      simpa using this

theorem cost_isNormalGenP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) (hGens aGens : List (Perm (Fin n))),
      (isNormalGenP n hGens aGens).cost O ≤ K * (n + hGens.length + aGens.length + 2) ^ K := by
  obtain ⟨Km, hKm⟩ := cost_memGenListP hO
  obtain ⟨Ks, hKs⟩ := cost_stepsP_polyB hO (B := fun X => 2 * X * X)
    (polyB_mul (polyB_mul (polyB_const 2) polyB_id) polyB_id)
  refine ⟨Ks + Km * 3 ^ Km + 2 * Km + 1, fun n hGens aGens => ?_⟩
  simp only [isNormalGenP, Prog.cost_bind]
  set N := n + hGens.length + aGens.length + 2
  have hN1 : 1 ≤ N := by omega
  have hc1 : (stepsP (normConjCands hGens aGens).length).cost O ≤ Ks * N ^ Ks := by
    refine (hKs (n + hGens.length + aGens.length) _ ?_).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le_rfl _))
    rw [length_normConjCands]
    have ha : aGens.length ≤ n + hGens.length + aGens.length := by omega
    have hh : hGens.length ≤ n + hGens.length + aGens.length := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha) hh
  have hc2 : (memGenListP n hGens (normConjCands hGens aGens)).cost O ≤
      Km * (2 * N * N + N) ^ Km := by
    refine (hKm n hGens (normConjCands hGens aGens)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    rw [length_normConjCands]
    have ha : aGens.length ≤ N := by omega
    have hh : hGens.length ≤ N := by omega
    have : 2 * aGens.length * hGens.length ≤ 2 * N * N :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha) hh
    omega
  have hc2' : Km * (2 * N * N + N) ^ Km ≤ Km * 3 ^ Km * N ^ (2 * Km) := by
    have hle : 2 * N * N + N ≤ 3 * N ^ 2 := by nlinarith
    calc Km * (2 * N * N + N) ^ Km ≤ Km * (3 * N ^ 2) ^ Km :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle Km)
      _ = Km * 3 ^ Km * N ^ (2 * Km) := by rw [mul_pow, ← pow_mul]; ring
  set K := Ks + Km * 3 ^ Km + 2 * Km + 1
  have e1 : Ks * N ^ Ks ≤ Ks * N ^ K :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by omega))
  have e2 : Km * 3 ^ Km * N ^ (2 * Km) ≤ Km * 3 ^ Km * N ^ K :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by omega))
  calc _ ≤ Ks * N ^ Ks + Km * 3 ^ Km * N ^ (2 * Km) := Nat.add_le_add hc1 (hc2.trans hc2')
    _ ≤ Ks * N ^ K + Km * 3 ^ Km * N ^ K := Nat.add_le_add e1 e2
    _ = (Ks + Km * 3 ^ Km) * N ^ K := by ring
    _ ≤ K * N ^ K := Nat.mul_le_mul_right _ (by omega)

/-! ### Normal closure, commutators, derived series, centralizer, and block action -/

theorem nat_factorial_lt_two_pow : ∀ n : ℕ, n.factorial < 2 ^ (n * n + 1)
  | 0 => by decide
  | n + 1 => by
    have ih := nat_factorial_lt_two_pow n
    have hle : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self (n := n)
    calc (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
      _ ≤ 2 ^ n * n.factorial := Nat.mul_le_mul_right _ hle
      _ < 2 ^ n * 2 ^ (n * n + 1) := Nat.mul_lt_mul_of_pos_left ih (by positivity)
      _ = 2 ^ (n + (n * n + 1)) := (pow_add 2 n (n * n + 1)).symm
      _ ≤ 2 ^ ((n + 1) * (n + 1) + 1) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

theorem two_mul_card_le_of_lt {H K : Subgroup (Perm (Fin n))} (hlt : H < K) :
    2 * Nat.card H ≤ Nat.card K := by
  have hle : H ≤ K := hlt.le
  have hne : H.subgroupOf K ≠ ⊤ := by
    intro htop
    apply hlt.not_ge
    intro x hx
    have hmem : (⟨x, hx⟩ : K) ∈ (⊤ : Subgroup K) := Subgroup.mem_top _
    rw [← htop] at hmem
    exact hmem
  have hcard : Nat.card (H.subgroupOf K) = Nat.card H := by
    refine Nat.card_congr ?_
    exact ⟨fun x => ⟨x.1.1, x.2⟩, fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hlag := Subgroup.index_mul_card (H.subgroupOf K)
  rw [hcard] at hlag
  have hfin : Finite K := Subtype.finite
  have hpos : 0 < (H.subgroupOf K).index := by
    by_contra h0
    have hz : (H.subgroupOf K).index = 0 := by omega
    rw [hz, zero_mul] at hlag
    have hcpos : 0 < Nat.card K := @Nat.card_pos K ⟨1⟩ hfin
    exact absurd hlag.symm (Nat.ne_of_gt hcpos)
  have hne1 : (H.subgroupOf K).index ≠ 1 := fun h1 => hne (Subgroup.index_eq_one.1 h1)
  have hge2 : 2 ≤ (H.subgroupOf K).index := by omega
  calc 2 * Nat.card H ≤ (H.subgroupOf K).index * Nat.card H :=
        Nat.mul_le_mul_right _ hge2
    _ = Nat.card K := hlag

theorem card_subgroup_le_factorial (H : Subgroup (Perm (Fin n))) :
    Nat.card H ≤ n.factorial := by
  let _ : Fintype H := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_le_of_injective (fun x : H => x.1) Subtype.val_injective).trans
    (by simp [Fintype.card_perm, Fintype.card_fin])

theorem genGroup_le_append_left (l₁ l₂ : List (Perm (Fin n))) :
    genGroup l₁ ≤ genGroup (l₁ ++ l₂) := by
  rw [genGroup_le_iff]
  intro g hg
  exact mem_genGroup_of_mem (List.mem_append_left _ hg)

theorem genGroup_le_append_right (l₁ l₂ : List (Perm (Fin n))) :
    genGroup l₂ ≤ genGroup (l₁ ++ l₂) := by
  rw [genGroup_le_iff]
  intro g hg
  exact mem_genGroup_of_mem (List.mem_append_right _ hg)

/-- The smallest subgroup of `Perm (Fin n)` containing `⟨sGens⟩` and normalized by `⟨aGens⟩`. -/
def normalClosureGen (aGens sGens : List (Perm (Fin n))) : Subgroup (Perm (Fin n)) :=
  sInf {K : Subgroup (Perm (Fin n)) |
    genGroup sGens ≤ K ∧ ∀ a ∈ genGroup aGens, ∀ k ∈ K, a * k * a⁻¹ ∈ K}

theorem genGroup_le_normalClosureGen (aGens sGens : List (Perm (Fin n))) :
    genGroup sGens ≤ normalClosureGen aGens sGens := by
  intro x hx
  rw [normalClosureGen, Subgroup.mem_sInf]
  intro K hK
  exact hK.1 hx

theorem conj_mem_normalClosureGen {aGens sGens : List (Perm (Fin n))}
    {a k : Perm (Fin n)} (ha : a ∈ genGroup aGens) (hk : k ∈ normalClosureGen aGens sGens) :
    a * k * a⁻¹ ∈ normalClosureGen aGens sGens := by
  rw [normalClosureGen, Subgroup.mem_sInf] at hk ⊢
  intro K hK
  exact hK.2 a ha k (hk K hK)

theorem normalClosureGen_le {aGens sGens : List (Perm (Fin n))} {K : Subgroup (Perm (Fin n))}
    (hs : genGroup sGens ≤ K) (hn : ∀ a ∈ genGroup aGens, ∀ k ∈ K, a * k * a⁻¹ ∈ K) :
    normalClosureGen aGens sGens ≤ K :=
  sInf_le ⟨hs, hn⟩

/-- Iterative step for `normalClosureP`, maintaining `s.length ≤ n * n`.

Uncharged local steps: building `normConjCands` (`O(|aGens| · |s| · n)` permutation operations,
charged via `stepsP`), plus those of `memGenListP` and `simsReduceP`. -/
def normalClosureAuxP (n : ℕ) (aGens : List (Perm (Fin n))) :
    ℕ → List (Perm (Fin n)) → GProg (List (Perm (Fin n)))
  | 0, s => pure s
  | k + 1, s => do
    let cands := normConjCands s aGens
    stepsP cands.length
    let ok ← memGenListP n s cands
    if ok = true then pure s else do
      let s' ← simsReduceP (s ++ cands)
      normalClosureAuxP n aGens k s'

/-- Compute a reduced generator list (length `≤ n * n`) for the `⟨aGens⟩`-normal closure of `⟨sGens⟩`.

Uncharged local steps: those of `simsReduceP` and `normalClosureAuxP`. -/
def normalClosureP (n : ℕ) (aGens sGens : List (Perm (Fin n))) : GProg (List (Perm (Fin n))) := do
  let s₀ ← simsReduceP sGens
  normalClosureAuxP n aGens (n * n + 1) s₀

theorem normalClosureAuxP_spec (O : GOracle) (n : ℕ) (aGens sGens : List (Perm (Fin n))) :
    ∀ (k : ℕ) (s : List (Perm (Fin n))),
      s.length ≤ n * n →
      genGroup sGens ≤ genGroup s →
      genGroup s ≤ normalClosureGen aGens sGens →
      2 ^ (n * n + 1 - k) ≤ Nat.card (genGroup s) →
      genGroup ((normalClosureAuxP n aGens k s).run O) = normalClosureGen aGens sGens ∧
        ((normalClosureAuxP n aGens k s).run O).length ≤ n * n := by
  intro k
  induction k with
  | zero =>
    intro s _ hs1 hs2 hcard
    exfalso
    have hlt := nat_factorial_lt_two_pow n
    have hle := card_subgroup_le_factorial (genGroup s)
    simp only [Nat.sub_zero] at hcard
    omega
  | succ k ih =>
    intro s hslen hs1 hs2 hcard
    simp only [normalClosureAuxP, Prog.run_bind]
    have hnorm_iff : (memGenListP n s (normConjCands s aGens)).run O = true ↔
        ∀ a ∈ genGroup aGens, ∀ h ∈ genGroup s, a * h * a⁻¹ ∈ genGroup s := by
      have := isNormalGenP_spec O n s aGens
      simpa [isNormalGenP, Prog.run_bind] using this
    cases hok : (memGenListP n s (normConjCands s aGens)).run O
    · simp only [Bool.false_eq_true, ↓reduceIte, Prog.run_bind, run_simsReduceP]
      set s' := tableGens (sims [] (s ++ normConjCands s aGens))
      have hs'_eq : genGroup s' = genGroup (s ++ normConjCands s aGens) := by
        simpa [run_simsReduceP] using (simsReduceP_spec O (s ++ normConjCands s aGens)).1
      have hs'_len : s'.length ≤ n * n := by
        simpa [run_simsReduceP] using (simsReduceP_spec O (s ++ normConjCands s aGens)).2
      have hss' : genGroup s ≤ genGroup s' := by
        rw [hs'_eq]; exact genGroup_le_append_left _ _
      have hne : genGroup s ≠ genGroup s' := by
        intro heq
        have hcand : ∀ x ∈ normConjCands s aGens, x ∈ genGroup s := by
          intro x hx
          rw [heq, hs'_eq]
          exact mem_genGroup_of_mem (List.mem_append_right _ hx)
        have htrue : (memGenListP n s (normConjCands s aGens)).run O = true :=
          (memGenListP_spec O n s (normConjCands s aGens)).2 hcand
        rw [htrue] at hok
        exact Bool.false_ne_true hok.symm
      have hlt : genGroup s < genGroup s' := lt_of_le_of_ne hss' hne
      have hs1' : genGroup sGens ≤ genGroup s' := hs1.trans hss'
      have hs2' : genGroup s' ≤ normalClosureGen aGens sGens := by
        rw [hs'_eq, genGroup_le_iff]
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hs2 (mem_genGroup_of_mem hx)
        · obtain ⟨a, ha, h, hh, rfl | rfl⟩ := mem_normConjCands.1 hx
          · exact conj_mem_normalClosureGen (mem_genGroup_of_mem ha) (hs2 (mem_genGroup_of_mem hh))
          · exact conj_mem_normalClosureGen
              ((genGroup aGens).inv_mem (mem_genGroup_of_mem ha)) (hs2 (mem_genGroup_of_mem hh))
      have hcard' : 2 ^ (n * n + 1 - k) ≤ Nat.card (genGroup s') := by
        have h2 := two_mul_card_le_of_lt hlt
        have hpow : 2 ^ (n * n + 1 - k) ≤ 2 * 2 ^ (n * n + 1 - (k + 1)) := by
          by_cases hk : k + 1 ≤ n * n + 1
          · have : n * n + 1 - k = (n * n + 1 - (k + 1)) + 1 := by omega
            rw [this, pow_succ']
          · have hz : n * n + 1 - k = 0 := by omega
            rw [hz, pow_zero]
            have hpos := Nat.two_pow_pos (n * n + 1 - (k + 1))
            omega
        calc 2 ^ (n * n + 1 - k) ≤ 2 * 2 ^ (n * n + 1 - (k + 1)) := hpow
          _ ≤ 2 * Nat.card (genGroup s) := Nat.mul_le_mul_left 2 hcard
          _ ≤ Nat.card (genGroup s') := h2
      exact ih s' hs'_len hs1' hs2' hcard'
    · simp only [↓reduceIte, Prog.run_pure']
      have hnorm : ∀ a ∈ genGroup aGens, ∀ h ∈ genGroup s, a * h * a⁻¹ ∈ genGroup s :=
        hnorm_iff.1 hok
      exact ⟨le_antisymm hs2 (normalClosureGen_le hs1 hnorm), hslen⟩

theorem normalClosureP_spec (O : GOracle) (n : ℕ) (aGens sGens : List (Perm (Fin n))) :
    genGroup ((normalClosureP n aGens sGens).run O) = normalClosureGen aGens sGens ∧
      ((normalClosureP n aGens sGens).run O).length ≤ n * n := by
  simp only [normalClosureP, Prog.run_bind, run_simsReduceP]
  have hs := simsReduceP_spec O sGens
  rw [run_simsReduceP] at hs
  refine normalClosureAuxP_spec O n aGens sGens (n * n + 1) _ hs.2 ?_ ?_ ?_
  · rw [hs.1]
  · rw [hs.1]; exact genGroup_le_normalClosureGen aGens sGens
  · have hfin : Finite (genGroup (tableGens (sims [] sGens))) := Subtype.finite
    have hpos := @Nat.card_pos _ ⟨1⟩ hfin
    simp only [Nat.sub_self, pow_zero]
    omega

theorem cost_normalClosureP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) (aGens sGens : List (Perm (Fin n))),
      (normalClosureP n aGens sGens).cost O ≤ K * (n + aGens.length + sGens.length + 2) ^ K := by
  obtain ⟨Kr, hKr⟩ := cost_simsReduceP hO
  obtain ⟨Km, hKm⟩ := cost_memGenListP hO
  obtain ⟨Ks, hKs⟩ := cost_stepsP_polyB hO (B := fun X => 2 * X ^ 3)
    (polyB_mul (polyB_const 2) (polyB_pow polyB_id 3))
  have hstep : ∃ Kc : ℕ, ∀ (n : ℕ) (aGens s : List (Perm (Fin n))), s.length ≤ n * n →
      let cands := normConjCands s aGens
      (stepsP cands.length).cost O + (memGenListP n s cands).cost O +
          (simsReduceP (s ++ cands)).cost O ≤
        Kc * (n + aGens.length + 2) ^ Kc := by
    refine ⟨Ks + Km * 4 ^ Km + Kr * 4 ^ Kr + 3 * Km + 3 * Kr + 4, fun n aGens s hslen => ?_⟩
    set N := n + aGens.length + 2
    have hN1 : 1 ≤ N := by omega
    have hn : n ≤ N := by omega
    have ha : aGens.length ≤ N := by omega
    have hsl : s.length ≤ N ^ 2 := by
      calc s.length ≤ n * n := hslen
        _ ≤ N * N := Nat.mul_le_mul hn hn
        _ = N ^ 2 := (sq N).symm
    have hclen : (normConjCands s aGens).length ≤ 2 * N ^ 3 := by
      rw [length_normConjCands]
      calc 2 * aGens.length * s.length ≤ 2 * N * N ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha) hsl
        _ = 2 * N ^ 3 := by ring
    have hc1 : (stepsP (normConjCands s aGens).length).cost O ≤ Ks * N ^ Ks := by
      refine (hKs (n + aGens.length) _ ?_).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le_rfl _))
      rw [length_normConjCands]
      have hn' : n ≤ n + aGens.length := Nat.le_add_right _ _
      have ha' : aGens.length ≤ n + aGens.length := Nat.le_add_left _ _
      calc 2 * aGens.length * s.length ≤ 2 * (n + aGens.length) * (n * n) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha') hslen
        _ ≤ 2 * (n + aGens.length) * ((n + aGens.length) * (n + aGens.length)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hn' hn')
        _ = 2 * (n + aGens.length) ^ 3 := by ring
    have harg1 : n + s.length + (normConjCands s aGens).length + 2 ≤ 4 * N ^ 3 := by
      have hN' : n + aGens.length + 2 = N := rfl
      have hNle3 : N ≤ N ^ 3 := by simpa using Nat.pow_le_pow_right hN1 (by norm_num : 1 ≤ 3)
      have hN23 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN1 (by norm_num)
      have h2le : 2 ≤ N ^ 3 := by
        have : 2 ≤ N := by omega
        exact this.trans hNle3
      calc n + s.length + (normConjCands s aGens).length + 2
          ≤ N + N ^ 2 + 2 * N ^ 3 := by omega
        _ ≤ N ^ 3 + N ^ 3 + 2 * N ^ 3 := by omega
        _ = 4 * N ^ 3 := by ring
    have harg2 : n + (s ++ normConjCands s aGens).length + 2 ≤ 4 * N ^ 3 := by
      rw [List.length_append]
      calc n + (s.length + (normConjCands s aGens).length) + 2
          = n + s.length + (normConjCands s aGens).length + 2 := by omega
        _ ≤ 4 * N ^ 3 := harg1
    have hc2 : (memGenListP n s (normConjCands s aGens)).cost O ≤ Km * 4 ^ Km * N ^ (3 * Km) := by
      refine (hKm n s (normConjCands s aGens)).trans ?_
      calc Km * (n + s.length + (normConjCands s aGens).length + 2) ^ Km
          ≤ Km * (4 * N ^ 3) ^ Km := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg1 Km)
        _ = Km * 4 ^ Km * N ^ (3 * Km) := by rw [mul_pow, ← pow_mul]; ring
    have hc3 : (simsReduceP (s ++ normConjCands s aGens)).cost O ≤ Kr * 4 ^ Kr * N ^ (3 * Kr) := by
      refine (hKr n (s ++ normConjCands s aGens)).trans ?_
      calc Kr * (n + (s ++ normConjCands s aGens).length + 2) ^ Kr
          ≤ Kr * (4 * N ^ 3) ^ Kr := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg2 Kr)
        _ = Kr * 4 ^ Kr * N ^ (3 * Kr) := by rw [mul_pow, ← pow_mul]; ring
    set Kc := Ks + Km * 4 ^ Km + Kr * 4 ^ Kr + 3 * Km + 3 * Kr + 4
    have e1 : Ks * N ^ Ks ≤ Ks * N ^ Kc :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by omega))
    have e2 : Km * 4 ^ Km * N ^ (3 * Km) ≤ Km * 4 ^ Km * N ^ Kc :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by omega))
    have e3 : Kr * 4 ^ Kr * N ^ (3 * Kr) ≤ Kr * 4 ^ Kr * N ^ Kc :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by omega))
    calc _ ≤ Ks * N ^ Ks + Km * 4 ^ Km * N ^ (3 * Km) + Kr * 4 ^ Kr * N ^ (3 * Kr) := by omega
      _ ≤ Ks * N ^ Kc + Km * 4 ^ Km * N ^ Kc + Kr * 4 ^ Kr * N ^ Kc := by omega
      _ = (Ks + Km * 4 ^ Km + Kr * 4 ^ Kr) * N ^ Kc := by ring
      _ ≤ Kc * N ^ Kc := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨Kc, hKc⟩ := hstep
  have haux : ∀ (k : ℕ) (n : ℕ) (aGens s : List (Perm (Fin n))), s.length ≤ n * n →
      (normalClosureAuxP n aGens k s).cost O ≤ k * (Kc * (n + aGens.length + 2) ^ Kc) := by
    intro k
    induction k with
    | zero => intro n aGens s _; simp [normalClosureAuxP]
    | succ k ih =>
      intro n aGens s hslen
      simp only [normalClosureAuxP, Prog.cost_bind]
      set cands := normConjCands s aGens
      have h123 := hKc n aGens s hslen
      have hrem : (if (memGenListP n s cands).run O = true then pure s else do
          let s' ← simsReduceP (s ++ cands)
          normalClosureAuxP n aGens k s').cost O ≤
          (simsReduceP (s ++ cands)).cost O + k * (Kc * (n + aGens.length + 2) ^ Kc) := by
        cases (memGenListP n s cands).run O
        · simp only [Bool.false_eq_true, ↓reduceIte, Prog.cost_bind, run_simsReduceP]
          have hs' : (tableGens (sims [] (s ++ cands))).length ≤ n * n := by
            simpa [run_simsReduceP] using (simsReduceP_spec O (s ++ cands)).2
          exact Nat.add_le_add_left (ih n aGens _ hs') _
        · simp
      calc (stepsP cands.length).cost O +
            ((memGenListP n s cands).cost O +
              (if (memGenListP n s cands).run O = true then pure s else do
                let s' ← simsReduceP (s ++ cands)
                normalClosureAuxP n aGens k s').cost O)
          ≤ ((stepsP cands.length).cost O + (memGenListP n s cands).cost O +
              (simsReduceP (s ++ cands)).cost O) +
            k * (Kc * (n + aGens.length + 2) ^ Kc) := by omega
        _ ≤ Kc * (n + aGens.length + 2) ^ Kc + k * (Kc * (n + aGens.length + 2) ^ Kc) :=
            Nat.add_le_add_right h123 _
        _ = (k + 1) * (Kc * (n + aGens.length + 2) ^ Kc) := by ring
  refine ⟨Kr + Kc + 3, fun n aGens sGens => ?_⟩
  simp only [normalClosureP, Prog.cost_bind, run_simsReduceP]
  set N := n + aGens.length + sGens.length + 2
  have hN1 : 1 ≤ N := by omega
  have h0 : (simsReduceP sGens).cost O ≤ Kr * N ^ Kr :=
    (hKr n sGens).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hs0 : (tableGens (sims [] sGens)).length ≤ n * n := by
    simpa [run_simsReduceP] using (simsReduceP_spec O sGens).2
  have ha : (normalClosureAuxP n aGens (n * n + 1) (tableGens (sims [] sGens))).cost O ≤
      Kc * N ^ (Kc + 2) := by
    refine (haux (n * n + 1) n aGens _ hs0).trans ?_
    have hnn1 : n * n + 1 ≤ N ^ 2 := by
      have : n + 1 ≤ N := by omega
      nlinarith
    have hKc_le : Kc * (n + aGens.length + 2) ^ Kc ≤ Kc * N ^ Kc :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    calc (n * n + 1) * (Kc * (n + aGens.length + 2) ^ Kc)
        ≤ N ^ 2 * (Kc * N ^ Kc) := Nat.mul_le_mul hnn1 hKc_le
      _ = Kc * N ^ (Kc + 2) := by rw [pow_add]; ring
  set K := Kr + Kc + 3
  have e1 : Kr * N ^ Kr ≤ Kr * N ^ K :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by omega))
  have e2 : Kc * N ^ (Kc + 2) ≤ Kc * N ^ K :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by omega))
  calc _ ≤ Kr * N ^ Kr + Kc * N ^ (Kc + 2) := Nat.add_le_add h0 ha
    _ ≤ Kr * N ^ K + Kc * N ^ K := Nat.add_le_add e1 e2
    _ = (Kr + Kc) * N ^ K := by ring
    _ ≤ K * N ^ K := Nat.mul_le_mul_right _ (by omega)

/-- Raw commutators `[g₁, g₂] = g₁ * g₂ * g₁⁻¹ * g₂⁻¹` for `g₁ ∈ gens₁`, `g₂ ∈ gens₂`. -/
def rawCommutators (gens₁ gens₂ : List (Perm (Fin n))) : List (Perm (Fin n)) :=
  gens₁.flatMap fun g₁ => gens₂.map fun g₂ => normPerm (⁅g₁, g₂⁆)

theorem length_rawCommutators (gens₁ gens₂ : List (Perm (Fin n))) :
    (rawCommutators gens₁ gens₂).length = gens₁.length * gens₂.length := by
  unfold rawCommutators
  induction gens₁ with
  | nil => simp
  | cons g gens₁ ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
    ring

theorem mem_rawCommutators {gens₁ gens₂ : List (Perm (Fin n))} {x : Perm (Fin n)} :
    x ∈ rawCommutators gens₁ gens₂ ↔
      ∃ g₁ ∈ gens₁, ∃ g₂ ∈ gens₂, x = ⁅g₁, g₂⁆ := by
  simp only [rawCommutators, List.mem_flatMap, List.mem_map, normPerm_eq]
  constructor
  · rintro ⟨g₁, h₁, g₂, h₂, rfl⟩; exact ⟨g₁, h₁, g₂, h₂, rfl⟩
  · rintro ⟨g₁, h₁, g₂, h₂, rfl⟩; exact ⟨g₁, h₁, g₂, h₂, rfl⟩

/-- Compute a reduced generator list for the commutator subgroup `⁅⟨gens₁⟩, ⟨gens₂⟩⁆`.

Uncharged local steps: forming `rawCommutators` (`O(|gens₁| · |gens₂| · n)` permutation operations,
charged by `stepsLinP (|gens₁| · |gens₂|)`) and those of `normalClosureP`. -/
def commutatorSubgroupP (n : ℕ) (gens₁ gens₂ : List (Perm (Fin n))) :
    GProg (List (Perm (Fin n))) := do
  let raw := rawCommutators gens₁ gens₂
  stepsLinP raw.length
  normalClosureP n (gens₁ ++ gens₂) raw

theorem commutator_eq_normalClosureGen (gens₁ gens₂ : List (Perm (Fin n))) :
    ⁅genGroup gens₁, genGroup gens₂⁆ =
      normalClosureGen (gens₁ ++ gens₂) (rawCommutators gens₁ gens₂) := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.commutator_le]
    intro x hx y hy
    have hstep1 : ∀ a ∈ gens₁, ∀ b ∈ genGroup gens₂,
        ⁅a, b⁆ ∈ normalClosureGen (gens₁ ++ gens₂) (rawCommutators gens₁ gens₂) := by
      intro a ha b hb
      unfold genGroup at hb
      induction hb using Subgroup.closure_induction with
      | mem b hb =>
        exact genGroup_le_normalClosureGen _ _ (mem_genGroup_of_mem (mem_rawCommutators.2
          ⟨a, ha, b, hb, rfl⟩))
      | one =>
        simp
      | mul b₁ b₂ _ _ ih₁ ih₂ =>
        have e : ⁅a, b₁ * b₂⁆ = ⁅a, b₁⁆ * (b₁ * ⁅a, b₂⁆ * b₁⁻¹) := by
          simp only [commutatorElement_def]; group
        rw [e]
        refine (normalClosureGen _ _).mul_mem ih₁ ?_
        exact conj_mem_normalClosureGen
          (genGroup_le_append_right gens₁ gens₂ (by assumption)) ih₂
      | inv b _ ih =>
        have e : ⁅a, b⁻¹⁆ = b⁻¹ * ⁅a, b⁆⁻¹ * b := by
          simp only [commutatorElement_def]; group
        have hb' : b⁻¹ ∈ genGroup (gens₁ ++ gens₂) :=
          (genGroup (gens₁ ++ gens₂)).inv_mem (genGroup_le_append_right gens₁ gens₂ (by assumption))
        rw [e]
        simpa using conj_mem_normalClosureGen hb' ((normalClosureGen _ _).inv_mem ih)
    unfold genGroup at hx
    induction hx using Subgroup.closure_induction with
    | mem a ha => exact hstep1 a ha y hy
    | one => simp
    | mul a₁ a₂ _ _ ih₁ ih₂ =>
      have e : ⁅a₁ * a₂, y⁆ = (a₁ * ⁅a₂, y⁆ * a₁⁻¹) * ⁅a₁, y⁆ := by
        simp only [commutatorElement_def]; group
      rw [e]
      refine (normalClosureGen _ _).mul_mem ?_ ih₁
      exact conj_mem_normalClosureGen
        (genGroup_le_append_left gens₁ gens₂ (by assumption)) ih₂
    | inv a _ ih =>
      have e : ⁅a⁻¹, y⁆ = a⁻¹ * ⁅a, y⁆⁻¹ * a := by
        simp only [commutatorElement_def]; group
      have ha' : a⁻¹ ∈ genGroup (gens₁ ++ gens₂) :=
        (genGroup (gens₁ ++ gens₂)).inv_mem (genGroup_le_append_left gens₁ gens₂ (by assumption))
      rw [e]
      simpa using conj_mem_normalClosureGen ha' ((normalClosureGen _ _).inv_mem ih)
  · refine normalClosureGen_le ?_ ?_
    · rw [genGroup_le_iff]
      intro x hx
      obtain ⟨g₁, h₁, g₂, h₂, rfl⟩ := mem_rawCommutators.1 hx
      exact Subgroup.commutator_mem_commutator (mem_genGroup_of_mem h₁) (mem_genGroup_of_mem h₂)
    · intro a ha k hk
      have hboth : ∀ u ∈ genGroup (gens₁ ++ gens₂),
          (∀ k ∈ ⁅genGroup gens₁, genGroup gens₂⁆,
            u * k * u⁻¹ ∈ ⁅genGroup gens₁, genGroup gens₂⁆) ∧
          (∀ k ∈ ⁅genGroup gens₁, genGroup gens₂⁆,
            u⁻¹ * k * u ∈ ⁅genGroup gens₁, genGroup gens₂⁆) := by
        intro u hu
        unfold genGroup at hu
        induction hu using Subgroup.closure_induction with
        | mem z hz =>
          have hgen : ∀ (w : Perm (Fin n)),
              (∀ x ∈ genGroup gens₁, ∀ y ∈ genGroup gens₂,
                w * ⁅x, y⁆ * w⁻¹ ∈ ⁅genGroup gens₁, genGroup gens₂⁆) →
              ∀ k ∈ ⁅genGroup gens₁, genGroup gens₂⁆,
                w * k * w⁻¹ ∈ ⁅genGroup gens₁, genGroup gens₂⁆ := by
            intro w hw k hk
            change k ∈ ⁅genGroup gens₁, genGroup gens₂⁆.comap (MulAut.conj w).toMonoidHom
            have hle : ⁅genGroup gens₁, genGroup gens₂⁆ ≤
                ⁅genGroup gens₁, genGroup gens₂⁆.comap (MulAut.conj w).toMonoidHom := by
              rw [Subgroup.commutator_le]
              intro x hx y hy
              exact hw x hx y hy
            exact hle hk
          rcases List.mem_append.1 hz with hz | hz
          · refine ⟨hgen z fun x hx y hy => ?_, hgen z⁻¹ fun x hx y hy => ?_⟩
            · have e : z * ⁅x, y⁆ * z⁻¹ = ⁅z * x, y⁆ * ⁅z, y⁆⁻¹ := by
                simp only [commutatorElement_def]; group
              rw [e]; exact Subgroup.mul_mem _
                (Subgroup.commutator_mem_commutator
                  (Subgroup.mul_mem _ (mem_genGroup_of_mem hz) hx) hy)
                (Subgroup.inv_mem _ (Subgroup.commutator_mem_commutator (mem_genGroup_of_mem hz) hy))
            · have e : z⁻¹ * ⁅x, y⁆ * z⁻¹⁻¹ = ⁅z⁻¹ * x, y⁆ * ⁅z⁻¹, y⁆⁻¹ := by
                simp only [commutatorElement_def]; group
              rw [e]; exact Subgroup.mul_mem _
                (Subgroup.commutator_mem_commutator
                  (Subgroup.mul_mem _ ((genGroup gens₁).inv_mem (mem_genGroup_of_mem hz)) hx) hy)
                (Subgroup.inv_mem _ (Subgroup.commutator_mem_commutator
                  ((genGroup gens₁).inv_mem (mem_genGroup_of_mem hz)) hy))
          · refine ⟨hgen z fun x hx y hy => ?_, hgen z⁻¹ fun x hx y hy => ?_⟩
            · have e : z * ⁅x, y⁆ * z⁻¹ = ⁅x, z⁆⁻¹ * ⁅x, z * y⁆ := by
                simp only [commutatorElement_def]; group
              rw [e]; exact Subgroup.mul_mem _
                (Subgroup.inv_mem _ (Subgroup.commutator_mem_commutator hx (mem_genGroup_of_mem hz)))
                (Subgroup.commutator_mem_commutator hx
                  (Subgroup.mul_mem _ (mem_genGroup_of_mem hz) hy))
            · have e : z⁻¹ * ⁅x, y⁆ * z⁻¹⁻¹ = ⁅x, z⁻¹⁆⁻¹ * ⁅x, z⁻¹ * y⁆ := by
                simp only [commutatorElement_def]; group
              rw [e]; exact Subgroup.mul_mem _
                (Subgroup.inv_mem _ (Subgroup.commutator_mem_commutator hx
                  ((genGroup gens₂).inv_mem (mem_genGroup_of_mem hz))))
                (Subgroup.commutator_mem_commutator hx
                  (Subgroup.mul_mem _ ((genGroup gens₂).inv_mem (mem_genGroup_of_mem hz)) hy))
        | one => constructor <;> intro k hk <;> simpa using hk
        | mul x y _ _ ihx ihy =>
          refine ⟨fun k hk => ?_, fun k hk => ?_⟩
          · have e : (x * y) * k * (x * y)⁻¹ = x * (y * k * y⁻¹) * x⁻¹ := by group
            rw [e]; exact ihx.1 _ (ihy.1 _ hk)
          · have e : (x * y)⁻¹ * k * (x * y) = y⁻¹ * (x⁻¹ * k * x) * y := by group
            rw [e]; exact ihy.2 _ (ihx.2 _ hk)
        | inv x _ ihx => exact ⟨ihx.2, fun k hk => by simpa using ihx.1 k hk⟩
      exact (hboth a ha).1 k hk

theorem commutatorSubgroupP_spec (O : GOracle) (n : ℕ) (gens₁ gens₂ : List (Perm (Fin n))) :
    genGroup ((commutatorSubgroupP n gens₁ gens₂).run O) = ⁅genGroup gens₁, genGroup gens₂⁆ ∧
      ((commutatorSubgroupP n gens₁ gens₂).run O).length ≤ n * n := by
  simp only [commutatorSubgroupP, Prog.run_bind]
  have hs := normalClosureP_spec O n (gens₁ ++ gens₂) (rawCommutators gens₁ gens₂)
  rw [← commutator_eq_normalClosureGen] at hs
  exact hs

theorem cost_commutatorSubgroupP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) (gens₁ gens₂ : List (Perm (Fin n))),
      (commutatorSubgroupP n gens₁ gens₂).cost O ≤ K * (n + gens₁.length + gens₂.length + 2) ^ K := by
  obtain ⟨Kn, hKn⟩ := cost_normalClosureP hO
  obtain ⟨Ks, hKs⟩ := cost_stepsLinP_polyB hO (B := fun X => X * X) (polyB_mul polyB_id polyB_id)
  refine ⟨Ks + 2 * Kn + 2, fun n gens₁ gens₂ => ?_⟩
  simp only [commutatorSubgroupP, Prog.cost_bind]
  set N := n + gens₁.length + gens₂.length + 2
  have hN1 : 1 ≤ N := by omega
  have hc1 : (stepsLinP (rawCommutators gens₁ gens₂).length).cost O ≤ Ks * N ^ Ks := by
    refine (hKs (n + gens₁.length + gens₂.length) _ ?_).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le_rfl _))
    rw [length_rawCommutators]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hc2 : (normalClosureP n (gens₁ ++ gens₂) (rawCommutators gens₁ gens₂)).cost O ≤
      Kn * N ^ (2 * Kn) := by
    refine (hKn n (gens₁ ++ gens₂) (rawCommutators gens₁ gens₂)).trans ?_
    have hle : n + (gens₁ ++ gens₂).length + (rawCommutators gens₁ gens₂).length + 2 ≤ N ^ 2 := by
      rw [List.length_append, length_rawCommutators]
      have h1 : gens₁.length ≤ N - 1 := by omega
      have h2 : gens₂.length ≤ N - 1 := by omega
      have hmul : gens₁.length * gens₂.length ≤ (N - 1) * (N - 1) := Nat.mul_le_mul h1 h2
      have hN' : n + gens₁.length + gens₂.length + 2 = N := rfl
      have hsq : N + (N - 1) * (N - 1) ≤ N ^ 2 := by
        have h2' : N ^ 2 = N * N := sq N
        rw [h2']
        zify [hN1]
        nlinarith
      omega
    calc Kn * (n + (gens₁ ++ gens₂).length + (rawCommutators gens₁ gens₂).length + 2) ^ Kn
        ≤ Kn * (N ^ 2) ^ Kn := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle Kn)
      _ = Kn * N ^ (2 * Kn) := by rw [← pow_mul]
  set K := Ks + 2 * Kn + 2
  have e1 : Ks * N ^ Ks ≤ Ks * N ^ K :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by omega))
  have e2 : Kn * N ^ (2 * Kn) ≤ Kn * N ^ K :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by omega))
  calc _ ≤ Ks * N ^ Ks + Kn * N ^ (2 * Kn) := Nat.add_le_add hc1 hc2
    _ ≤ Ks * N ^ K + Kn * N ^ K := Nat.add_le_add e1 e2
    _ = (Ks + Kn) * N ^ K := by ring
    _ ≤ K * N ^ K := Nat.mul_le_mul_right _ (by omega)

/-- Compute a reduced generator list for the derived subgroup `[H, H]` of `H = ⟨gens⟩`.

Uncharged local steps: those of `commutatorSubgroupP`. -/
def derivedSubgroupP (n : ℕ) (gens : List (Perm (Fin n))) : GProg (List (Perm (Fin n))) :=
  commutatorSubgroupP n gens gens

theorem derivedSubgroupP_spec (O : GOracle) (n : ℕ) (gens : List (Perm (Fin n))) :
    genGroup ((derivedSubgroupP n gens).run O) = ⁅genGroup gens, genGroup gens⁆ ∧
      ((derivedSubgroupP n gens).run O).length ≤ n * n :=
  commutatorSubgroupP_spec O n gens gens

theorem cost_derivedSubgroupP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) (gens : List (Perm (Fin n))),
      (derivedSubgroupP n gens).cost O ≤ K * (n + gens.length + 2) ^ K := by
  obtain ⟨K, hK⟩ := cost_commutatorSubgroupP hO
  refine ⟨K * 2 ^ K + 1, fun n gens => ?_⟩
  refine (hK n gens gens).trans ?_
  set N := n + gens.length + 2
  have hN1 : 1 ≤ N := by omega
  have hle : n + gens.length + gens.length + 2 ≤ 2 * N := by omega
  calc K * (n + gens.length + gens.length + 2) ^ K
      ≤ K * (2 * N) ^ K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle K)
    _ = K * 2 ^ K * N ^ K := by rw [mul_pow]; ring
    _ ≤ (K * 2 ^ K + 1) * N ^ (K * 2 ^ K + 1) := by
        apply Nat.mul_le_mul (by omega)
        exact Nat.pow_le_pow_right hN1 (by
          calc K ≤ K * 2 ^ K := Nat.le_mul_of_pos_right K (by positivity)
            _ ≤ K * 2 ^ K + 1 := Nat.le_succ _)

/-- Iterative helper for `solvableResidualP`, maintaining `s.length ≤ n * n`.

Uncharged local steps: those of `derivedSubgroupP` and `isSubgroupGenP`. -/
def solvableResidualAuxP (n : ℕ) : ℕ → List (Perm (Fin n)) → GProg (List (Perm (Fin n)))
  | 0, s => pure s
  | k + 1, s => do
    let s' ← derivedSubgroupP n s
    let same ← isSubgroupGenP n s s'
    if same = true then pure s else solvableResidualAuxP n k s'

/-- Compute a reduced generator list for the solvable residual `H^∞` of `H = ⟨gens⟩`.

Uncharged local steps: those of `simsReduceP` and `solvableResidualAuxP`. -/
def solvableResidualP (n : ℕ) (gens : List (Perm (Fin n))) : GProg (List (Perm (Fin n))) := do
  let s₀ ← simsReduceP gens
  solvableResidualAuxP n (n * n + 1) s₀

/-- Test whether `⟨gens⟩` is solvable by testing whether its solvable residual is trivial.

Uncharged local steps: `O(n²)` checks of `firstMoved`, charged by `stepsLinP r.length`. -/
def isSolvableGenP (n : ℕ) (gens : List (Perm (Fin n))) : GProg Bool := do
  let r ← solvableResidualP n gens
  stepsLinP r.length
  pure (r.all fun g => (firstMoved g).isNone)

/-- Filter `candidates` for elements centralizing `⟨gens⟩`.

Uncharged local steps: `O(|candidates| · |gens| · n)` permutation multiplications, charged by
`stepsLinP ((candidates.length + 1) * (gens.length + 1) * (n + 1))`. -/
def centralizerInListP (n : ℕ) (gens candidates : List (Perm (Fin n))) :
    GProg (List (Perm (Fin n))) := do
  stepsLinP ((candidates.length + 1) * (gens.length + 1) * (n + 1))
  pure (candidates.filter fun c => gens.all fun g => decide (c * g = g * c))

/-- Find `c ∈ candidates` conjugating `g₁` to `g₂` (`c * g₁ * c⁻¹ = g₂`).

Uncharged local steps: `O(|candidates| · n)` conjugations, charged by
`stepsLinP ((candidates.length + 1) * (n + 1))`. -/
def findConjugatorInListP (n : ℕ) (g₁ g₂ : Perm (Fin n)) (candidates : List (Perm (Fin n))) :
    GProg (Option (Perm (Fin n))) := do
  stepsLinP ((candidates.length + 1) * (n + 1))
  pure (candidates.find? fun c => decide (c * g₁ * c⁻¹ = g₂))

/-- Induce a permutation `g : Perm (Fin n)` on a list of blocks `B : List (List (Fin n))`.
Returns `1` if the block map is not a bijection on `Fin B.length`. -/
def induceOnBlocks (B : List (List (Fin n))) (g : Perm (Fin n)) : Perm (Fin B.length) :=
  let BA := B.toArray
  let mapArr : Array (Fin B.length) := Array.ofFn fun i : Fin B.length =>
    match (BA[i.1]'(by simp [BA])).head? with
    | none => i
    | some x => ((List.finRange B.length).find? fun j =>
        decide (g x ∈ BA[j.1]'(by simp [BA]))).getD i
  let mapIdx : Fin B.length → Fin B.length := fun i => mapArr[i.1]'(by simp [mapArr])
  let invArr : Array (Fin B.length) := Array.ofFn fun j : Fin B.length =>
    ((List.finRange B.length).find? fun (i : Fin B.length) =>
      decide ((mapIdx i).1 = j.1)).getD j
  let invIdx : Fin B.length → Fin B.length := fun j => invArr[j.1]'(by simp [invArr])
  let okLeft : Bool := (List.finRange B.length).all fun i => decide ((invIdx (mapIdx i)).1 = i.1)
  let okRight : Bool := (List.finRange B.length).all fun j => decide ((mapIdx (invIdx j)).1 = j.1)
  if h : okLeft = true ∧ okRight = true then
    normPerm ⟨mapIdx, invIdx,
      fun i => Fin.ext (by simpa [okLeft] using (List.all_eq_true.1 h.1) i (List.mem_finRange i)),
      fun j => Fin.ext (by simpa [okRight] using (List.all_eq_true.1 h.2) j (List.mem_finRange j))⟩
  else 1

/-- Compute the permutations induced by `gens` on a block system `B`.

Uncharged local steps: `O(|gens| · (|B| · ∑|B_j| + |B|²))` array and membership lookups,
charged by `stepsLinP (gens.length * (B.length * (B.map List.length).sum + B.length * B.length + 1) + 1)`. -/
def induceOnBlocksP (B : List (List (Fin n))) (gens : List (Perm (Fin n))) :
    GProg (List (Perm (Fin B.length))) := do
  stepsLinP (gens.length * (B.length * (B.map List.length).sum + B.length * B.length + 1) + 1)
  pure (gens.map (induceOnBlocks B))

theorem commutator_self_le (H : Subgroup (Perm (Fin n))) : ⁅H, H⁆ ≤ H := by
  rw [Subgroup.commutator_le]
  intro x hx y hy
  simp only [commutatorElement_def]
  exact H.mul_mem (H.mul_mem (H.mul_mem hx hy) (H.inv_mem hx)) (H.inv_mem hy)

theorem derivedSeries_map_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    ∀ m : ℕ, (Subgroup.derivedSeries G₁ m).map e.toMonoidHom = Subgroup.derivedSeries G₂ m
  | 0 => by ext x; simp
  | m + 1 => by
    rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ, Subgroup.map_commutator,
      derivedSeries_map_mulEquiv e m]

theorem derivedSeries_map_commutator (H : Subgroup (Perm (Fin n))) :
    ∀ m : ℕ, (Subgroup.derivedSeries ↥(⁅(⊤ : Subgroup H), ⊤⁆ : Subgroup H) m).map
        (⁅(⊤ : Subgroup H), ⊤⁆ : Subgroup H).subtype =
      Subgroup.derivedSeries ↥H (m + 1)
  | 0 => by
    rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_zero]
    ext x
    simp
  | m + 1 => by
    rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ, Subgroup.map_commutator,
      derivedSeries_map_commutator H m]

theorem isSolvable_iff_commutator_solvable (H : Subgroup (Perm (Fin n))) :
    Group.IsSolvable ↥H ↔ Group.IsSolvable ↥(⁅H, H⁆ : Subgroup (Perm (Fin n))) := by
  have hmap_top : (⊤ : Subgroup H).map H.subtype = H := by ext x; simp
  have him : (⁅(⊤ : Subgroup H), ⊤⁆ : Subgroup H).map H.subtype = ⁅H, H⁆ := by
    rw [Subgroup.map_commutator, hmap_top]
  let e : ↥(⁅(⊤ : Subgroup H), ⊤⁆ : Subgroup H) ≃* ↥(⁅H, H⁆ : Subgroup (Perm (Fin n))) :=
    (Subgroup.equivMapOfInjective _ H.subtype H.subtype_injective).trans
      (MulEquiv.subgroupCongr him)
  constructor
  · rintro ⟨m, hm⟩
    have hm1 : Subgroup.derivedSeries ↥H (m + 1) = ⊥ := by
      rw [Subgroup.derivedSeries_succ, hm]
      simp
    have hNbot : Subgroup.derivedSeries ↥(⁅(⊤ : Subgroup H), ⊤⁆ : Subgroup H) m = ⊥ := by
      apply Subgroup.map_injective (⁅(⊤ : Subgroup H), ⊤⁆ : Subgroup H).subtype_injective
      rw [derivedSeries_map_commutator, hm1, Subgroup.map_bot]
    refine ⟨m, ?_⟩
    rw [← derivedSeries_map_mulEquiv e m, hNbot, Subgroup.map_bot]
  · rintro ⟨m, hm⟩
    have hNbot : Subgroup.derivedSeries ↥(⁅(⊤ : Subgroup H), ⊤⁆ : Subgroup H) m = ⊥ := by
      apply Subgroup.map_injective (show Function.Injective e.toMonoidHom from e.injective)
      rw [derivedSeries_map_mulEquiv e m, hm, Subgroup.map_bot]
    refine ⟨m + 1, ?_⟩
    rw [← derivedSeries_map_commutator H m, hNbot, Subgroup.map_bot]

theorem perfect_iff_bot_of_isSolvable {H : Subgroup (Perm (Fin n))} (hperf : ⁅H, H⁆ = H) :
    H = ⊥ ↔ Group.IsSolvable ↥H := by
  constructor
  · rintro rfl
    exact ⟨0, Subsingleton.elim _ _⟩
  · intro hS
    have hmap_top : (⊤ : Subgroup H).map H.subtype = H := by ext x; simp
    have htop : (⁅(⊤ : Subgroup H), ⊤⁆ : Subgroup H) = ⊤ := by
      apply Subgroup.map_injective H.subtype_injective
      rw [Subgroup.map_commutator, hmap_top, hperf]
    have hds : ∀ m : ℕ, Subgroup.derivedSeries ↥H m = ⊤ := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [Subgroup.derivedSeries_succ, ih, htop]
    obtain ⟨m, hm⟩ := hS
    have htb : (⊤ : Subgroup H) = ⊥ := (hds m).symm.trans hm
    rw [eq_bot_iff]
    intro x _
    have hx : (⟨x, ‹_›⟩ : H) ∈ (⊥ : Subgroup H) := htb ▸ Subgroup.mem_top _
    exact Subtype.ext_iff.1 (Subgroup.mem_bot.1 hx)

theorem solvableResidualAuxP_spec (O : GOracle) (n : ℕ) :
    ∀ (k : ℕ) (s : List (Perm (Fin n))),
      s.length ≤ n * n →
      Nat.card (genGroup s) < 2 ^ k →
      genGroup ((solvableResidualAuxP n k s).run O) ≤ genGroup s ∧
      ⁅genGroup ((solvableResidualAuxP n k s).run O),
        genGroup ((solvableResidualAuxP n k s).run O)⁆ =
          genGroup ((solvableResidualAuxP n k s).run O) ∧
      (genGroup ((solvableResidualAuxP n k s).run O) = ⊥ ↔ Group.IsSolvable (genGroup s)) ∧
      ((solvableResidualAuxP n k s).run O).length ≤ n * n := by
  intro k
  induction k with
  | zero =>
    intro s _ hlt
    exfalso
    have hfin : Finite (genGroup s) := Subtype.finite
    have := @Nat.card_pos _ ⟨1⟩ hfin
    omega
  | succ k ih =>
    intro s hslen hlt
    simp only [solvableResidualAuxP, Prog.run_bind]
    set s' := (derivedSubgroupP n s).run O
    have hs'_spec := derivedSubgroupP_spec O n s
    have hs'_eq : genGroup s' = ⁅genGroup s, genGroup s⁆ := hs'_spec.1
    have hs'_len : s'.length ≤ n * n := hs'_spec.2
    have hle_s : genGroup s' ≤ genGroup s := by
      rw [hs'_eq]; exact commutator_self_le _
    cases hsame : (isSubgroupGenP n s s').run O
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : ¬ (genGroup s ≤ genGroup s') := by
        intro hsub
        have ht := (isSubgroupGenP_spec O n s s').2 hsub
        rw [ht] at hsame
        exact Bool.false_ne_true hsame.symm
      have hlt_sub : genGroup s' < genGroup s := lt_of_le_of_ne hle_s (fun h => hne (le_of_eq h.symm))
      have h2 := two_mul_card_le_of_lt hlt_sub
      have hcard' : Nat.card (genGroup s') < 2 ^ k := by
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
        omega
      obtain ⟨hsub', hperf', hsolv', hlen'⟩ := ih s' hs'_len hcard'
      refine ⟨hsub'.trans hle_s, hperf', ?_, hlen'⟩
      rw [hsolv', hs'_eq]
      exact (isSolvable_iff_commutator_solvable (genGroup s)).symm
    · simp only [↓reduceIte, Prog.run_pure']
      have hsub : genGroup s ≤ genGroup s' := (isSubgroupGenP_spec O n s s').1 hsame
      have hperf : ⁅genGroup s, genGroup s⁆ = genGroup s := by
        rw [← hs'_eq]
        exact le_antisymm hle_s hsub
      exact ⟨le_rfl, hperf, perfect_iff_bot_of_isSolvable hperf, hslen⟩

theorem solvableResidualP_spec (O : GOracle) (n : ℕ) (gens : List (Perm (Fin n))) :
    genGroup ((solvableResidualP n gens).run O) ≤ genGroup gens ∧
    ⁅genGroup ((solvableResidualP n gens).run O),
      genGroup ((solvableResidualP n gens).run O)⁆ =
        genGroup ((solvableResidualP n gens).run O) ∧
    (genGroup ((solvableResidualP n gens).run O) = ⊥ ↔ Group.IsSolvable (genGroup gens)) ∧
    ((solvableResidualP n gens).run O).length ≤ n * n := by
  simp only [solvableResidualP, Prog.run_bind, run_simsReduceP]
  have hs := simsReduceP_spec O gens
  rw [run_simsReduceP] at hs
  have hlt : Nat.card (genGroup (tableGens (sims [] gens))) < 2 ^ (n * n + 1) :=
    (card_subgroup_le_factorial _).trans_lt (nat_factorial_lt_two_pow n)
  obtain ⟨h1, h2, h3, h4⟩ := solvableResidualAuxP_spec O n (n * n + 1) _ hs.2 hlt
  rw [hs.1] at h1 h3
  exact ⟨h1, h2, h3, h4⟩

theorem cost_solvableResidualP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) (gens : List (Perm (Fin n))),
      (solvableResidualP n gens).cost O ≤ K * (n + gens.length + 2) ^ K := by
  obtain ⟨Kr, hKr⟩ := cost_simsReduceP hO
  obtain ⟨Kd, hKd⟩ := cost_derivedSubgroupP hO
  obtain ⟨Ki, hKi⟩ := cost_isSubgroupGenP hO
  have hstep : ∃ Kc : ℕ, ∀ (n : ℕ) (s : List (Perm (Fin n))), s.length ≤ n * n →
      let s' := (derivedSubgroupP n s).run O
      (derivedSubgroupP n s).cost O + (isSubgroupGenP n s s').cost O ≤ Kc * (n + 2) ^ Kc := by
    refine ⟨Kd * 2 ^ Kd + Ki * 3 ^ Ki + 2 * Kd + 2 * Ki + 2, fun n s hslen => ?_⟩
    set N := n + 2
    have hN1 : 1 ≤ N := by omega
    have hs'len : ((derivedSubgroupP n s).run O).length ≤ n * n :=
      (derivedSubgroupP_spec O n s).2
    have hns : n + s.length + 2 ≤ 2 * N ^ 2 := by
      have hN' : n + 2 = N := rfl
      have : n + 2 ≤ N ^ 2 := by rw [hN', sq]; exact Nat.le_mul_self N
      have : s.length ≤ N ^ 2 := hslen.trans (by
        have hnN : n ≤ N := by omega
        calc n * n ≤ N * N := Nat.mul_le_mul hnN hnN
          _ = N ^ 2 := (sq N).symm)
      omega
    have hc1 : (derivedSubgroupP n s).cost O ≤ Kd * 2 ^ Kd * N ^ (2 * Kd) := by
      refine (hKd n s).trans ?_
      calc Kd * (n + s.length + 2) ^ Kd ≤ Kd * (2 * N ^ 2) ^ Kd :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hns Kd)
        _ = Kd * 2 ^ Kd * N ^ (2 * Kd) := by rw [mul_pow, ← pow_mul]; ring
    have hns' : n + s.length + ((derivedSubgroupP n s).run O).length + 2 ≤ 3 * N ^ 2 := by
      have hN' : n + 2 = N := rfl
      have h1 : n + 2 ≤ N ^ 2 := by rw [hN', sq]; exact Nat.le_mul_self N
      have hnN : n ≤ N := by omega
      have hnn : n * n ≤ N ^ 2 := by rw [sq]; exact Nat.mul_le_mul hnN hnN
      have h2 : s.length ≤ N ^ 2 := hslen.trans hnn
      have h3 : ((derivedSubgroupP n s).run O).length ≤ N ^ 2 := hs'len.trans hnn
      omega
    have hc2 : (isSubgroupGenP n s ((derivedSubgroupP n s).run O)).cost O ≤
        Ki * 3 ^ Ki * N ^ (2 * Ki) := by
      refine (hKi n s _).trans ?_
      calc Ki * (n + s.length + ((derivedSubgroupP n s).run O).length + 2) ^ Ki
          ≤ Ki * (3 * N ^ 2) ^ Ki := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hns' Ki)
        _ = Ki * 3 ^ Ki * N ^ (2 * Ki) := by rw [mul_pow, ← pow_mul]; ring
    set Kc := Kd * 2 ^ Kd + Ki * 3 ^ Ki + 2 * Kd + 2 * Ki + 2
    have e1 := Nat.mul_le_mul_left (Kd * 2 ^ Kd) (Nat.pow_le_pow_right hN1 (by omega : 2 * Kd ≤ Kc))
    have e2 := Nat.mul_le_mul_left (Ki * 3 ^ Ki) (Nat.pow_le_pow_right hN1 (by omega : 2 * Ki ≤ Kc))
    calc _ ≤ Kd * 2 ^ Kd * N ^ (2 * Kd) + Ki * 3 ^ Ki * N ^ (2 * Ki) := Nat.add_le_add hc1 hc2
      _ ≤ Kd * 2 ^ Kd * N ^ Kc + Ki * 3 ^ Ki * N ^ Kc := Nat.add_le_add e1 e2
      _ = (Kd * 2 ^ Kd + Ki * 3 ^ Ki) * N ^ Kc := by ring
      _ ≤ Kc * N ^ Kc := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨Kc, hKc⟩ := hstep
  have haux : ∀ (k n : ℕ) (s : List (Perm (Fin n))), s.length ≤ n * n →
      (solvableResidualAuxP n k s).cost O ≤ k * (Kc * (n + 2) ^ Kc) := by
    intro k
    induction k with
    | zero => intro n s _; simp [solvableResidualAuxP]
    | succ k ih =>
      intro n s hslen
      simp only [solvableResidualAuxP, Prog.cost_bind]
      set s' := (derivedSubgroupP n s).run O
      have hs'len : s'.length ≤ n * n := (derivedSubgroupP_spec O n s).2
      have h12 := hKc n s hslen
      have hrem : (if (isSubgroupGenP n s s').run O = true then pure s else
          solvableResidualAuxP n k s').cost O ≤ k * (Kc * (n + 2) ^ Kc) := by
        cases (isSubgroupGenP n s s').run O
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih n s' hs'len
        · simp
      calc (derivedSubgroupP n s).cost O + ((isSubgroupGenP n s s').cost O + _)
          ≤ ((derivedSubgroupP n s).cost O + (isSubgroupGenP n s s').cost O) +
            k * (Kc * (n + 2) ^ Kc) := by omega
        _ ≤ Kc * (n + 2) ^ Kc + k * (Kc * (n + 2) ^ Kc) := Nat.add_le_add_right h12 _
        _ = (k + 1) * (Kc * (n + 2) ^ Kc) := by ring
  refine ⟨Kr + Kc + 3, fun n gens => ?_⟩
  simp only [solvableResidualP, Prog.cost_bind, run_simsReduceP]
  set N := n + gens.length + 2
  have hN1 : 1 ≤ N := by omega
  have h0 : (simsReduceP gens).cost O ≤ Kr * N ^ Kr := hKr n gens
  have hs0 : (tableGens (sims [] gens)).length ≤ n * n := by
    simpa [run_simsReduceP] using (simsReduceP_spec O gens).2
  have ha : (solvableResidualAuxP n (n * n + 1) (tableGens (sims [] gens))).cost O ≤
      Kc * N ^ (Kc + 2) := by
    refine (haux (n * n + 1) n _ hs0).trans ?_
    have hnn1 : n * n + 1 ≤ N ^ 2 := by
      have h1 : n + 1 ≤ N := by omega
      calc n * n + 1 ≤ (n + 1) * (n + 1) := by nlinarith
        _ ≤ N * N := Nat.mul_le_mul h1 h1
        _ = N ^ 2 := (sq N).symm
    have hle : Kc * (n + 2) ^ Kc ≤ Kc * N ^ Kc :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    calc (n * n + 1) * (Kc * (n + 2) ^ Kc) ≤ N ^ 2 * (Kc * N ^ Kc) := Nat.mul_le_mul hnn1 hle
      _ = Kc * N ^ (Kc + 2) := by rw [pow_add]; ring
  set K := Kr + Kc + 3
  have e1 := Nat.mul_le_mul_left Kr (Nat.pow_le_pow_right hN1 (by omega : Kr ≤ K))
  have e2 := Nat.mul_le_mul_left Kc (Nat.pow_le_pow_right hN1 (by omega : Kc + 2 ≤ K))
  calc _ ≤ Kr * N ^ Kr + Kc * N ^ (Kc + 2) := Nat.add_le_add h0 ha
    _ ≤ Kr * N ^ K + Kc * N ^ K := Nat.add_le_add e1 e2
    _ = (Kr + Kc) * N ^ K := by ring
    _ ≤ K * N ^ K := Nat.mul_le_mul_right _ (by omega)

theorem isSolvableGenP_spec (O : GOracle) (n : ℕ) (gens : List (Perm (Fin n))) :
    (isSolvableGenP n gens).run O = true ↔ Group.IsSolvable ↥(genGroup gens) := by
  simp only [isSolvableGenP, Prog.run_bind, Prog.run_pure', List.all_eq_true,
    Option.isNone_iff_eq_none, firstMoved_eq_none]
  have hr := solvableResidualP_spec O n gens
  rw [← hr.2.2.1]
  constructor
  · intro hall
    rw [eq_bot_iff, genGroup_le_iff]
    intro g hg
    simpa [Subgroup.mem_bot] using hall g hg
  · intro hbot g hg
    have : g ∈ (⊥ : Subgroup (Perm (Fin n))) := hbot ▸ mem_genGroup_of_mem hg
    exact Subgroup.mem_bot.1 this

theorem cost_isSolvableGenP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) (gens : List (Perm (Fin n))),
      (isSolvableGenP n gens).cost O ≤ K * (n + gens.length + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨Kr, hKr⟩ := cost_solvableResidualP hO
  refine ⟨Kr + K₀ * 3 ^ K₀ + 3, fun n gens => ?_⟩
  simp only [isSolvableGenP, Prog.cost_bind, Prog.cost_pure', add_zero]
  set N := n + gens.length + 2
  have hN1 : 1 ≤ N := by omega
  have h1 : (solvableResidualP n gens).cost O ≤ Kr * N ^ Kr := hKr n gens
  have hrlen : ((solvableResidualP n gens).run O).length ≤ n * n :=
    (solvableResidualP_spec O n gens).2.2.2
  have h2 : (stepsLinP ((solvableResidualP n gens).run O).length).cost O ≤
      (K₀ * 3 ^ K₀) * N ^ 2 := by
    have hn2 : n * n ≤ N ^ 2 := by
      have hnN : n ≤ N := by omega
      calc n * n ≤ N * N := Nat.mul_le_mul hnN hnN
        _ = N ^ 2 := (sq N).symm
    calc (stepsLinP ((solvableResidualP n gens).run O).length).cost O
        ≤ ((solvableResidualP n gens).run O).length * (K₀ * 3 ^ K₀) := cost_stepsLinP hK₀ _
      _ ≤ (n * n) * (K₀ * 3 ^ K₀) := Nat.mul_le_mul_right _ hrlen
      _ ≤ N ^ 2 * (K₀ * 3 ^ K₀) := Nat.mul_le_mul_right _ hn2
      _ = (K₀ * 3 ^ K₀) * N ^ 2 := by ring
  set K := Kr + K₀ * 3 ^ K₀ + 3
  have e1 := Nat.mul_le_mul_left Kr (Nat.pow_le_pow_right hN1 (by omega : Kr ≤ K))
  have e2 := Nat.mul_le_mul_left (K₀ * 3 ^ K₀) (Nat.pow_le_pow_right hN1 (by omega : 2 ≤ K))
  calc _ ≤ Kr * N ^ Kr + (K₀ * 3 ^ K₀) * N ^ 2 := Nat.add_le_add h1 h2
    _ ≤ Kr * N ^ K + (K₀ * 3 ^ K₀) * N ^ K := Nat.add_le_add e1 e2
    _ = (Kr + K₀ * 3 ^ K₀) * N ^ K := by ring
    _ ≤ K * N ^ K := Nat.mul_le_mul_right _ (by omega)

theorem centralizerInListP_spec (O : GOracle) (n : ℕ) (gens candidates : List (Perm (Fin n)))
    (c : Perm (Fin n)) :
    c ∈ (centralizerInListP n gens candidates).run O ↔
      c ∈ candidates ∧ ∀ h ∈ genGroup gens, c * h = h * c := by
  simp only [centralizerInListP, Prog.run_bind, Prog.run_pure', List.mem_filter, List.all_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hc, hall⟩
    refine ⟨hc, fun h hh => ?_⟩
    unfold genGroup at hh
    induction hh using Subgroup.closure_induction with
    | mem g hg => exact hall g hg
    | one => simp
    | mul a b _ _ iha ihb =>
      calc c * (a * b) = (c * a) * b := by group
        _ = (a * c) * b := by rw [iha]
        _ = a * (c * b) := by group
        _ = a * (b * c) := by rw [ihb]
        _ = (a * b) * c := by group
    | inv a _ iha =>
      have : c * a⁻¹ = a⁻¹ * (a * c * a⁻¹) := by group
      rw [this, ← iha]
      group
  · rintro ⟨hc, hall⟩
    exact ⟨hc, fun g hg => hall g (mem_genGroup_of_mem hg)⟩

theorem cost_centralizerInListP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) (gens candidates : List (Perm (Fin n))),
      (centralizerInListP n gens candidates).cost O ≤
        K * (n + gens.length + candidates.length + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hc : O.cost (.prim .step) ≤ K₀ * 3 ^ K₀ := hK₀ (.prim .step)
  refine ⟨K₀ * 3 ^ K₀ + 3, fun n gens candidates => ?_⟩
  simp only [centralizerInListP, Prog.cost_bind, Prog.cost_pure', add_zero]
  set N := n + gens.length + candidates.length + 2
  have hN1 : 1 ≤ N := by omega
  have hlen : (candidates.length + 1) * (gens.length + 1) * (n + 1) ≤ N ^ 3 := by
    have h1 : candidates.length + 1 ≤ N := by omega
    have h2 : gens.length + 1 ≤ N := by omega
    have h3 : n + 1 ≤ N := by omega
    calc (candidates.length + 1) * (gens.length + 1) * (n + 1)
        ≤ N * N * N := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      _ = N ^ 3 := by ring
  calc (stepsLinP ((candidates.length + 1) * (gens.length + 1) * (n + 1))).cost O
      ≤ (candidates.length + 1) * (gens.length + 1) * (n + 1) * (K₀ * 3 ^ K₀) := cost_stepsLinP hK₀ _
    _ ≤ N ^ 3 * (K₀ * 3 ^ K₀) := Nat.mul_le_mul_right _ hlen
    _ = (K₀ * 3 ^ K₀) * N ^ 3 := by ring
    _ ≤ (K₀ * 3 ^ K₀ + 3) * N ^ (K₀ * 3 ^ K₀ + 3) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hN1 (by omega))

theorem findConjugatorInListP_spec (O : GOracle) (n : ℕ) (g₁ g₂ : Perm (Fin n))
    (candidates : List (Perm (Fin n))) :
    match (findConjugatorInListP n g₁ g₂ candidates).run O with
    | none => ∀ c ∈ candidates, c * g₁ * c⁻¹ ≠ g₂
    | some c => c ∈ candidates ∧ c * g₁ * c⁻¹ = g₂ := by
  simp only [findConjugatorInListP, Prog.run_bind, Prog.run_pure']
  cases hf : candidates.find? fun c => decide (c * g₁ * c⁻¹ = g₂) with
  | none =>
    intro c hc
    have := List.find?_eq_none.1 hf c hc
    simpa using this
  | some c =>
    exact ⟨List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩

theorem cost_findConjugatorInListP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) (g₁ g₂ : Perm (Fin n)) (candidates : List (Perm (Fin n))),
      (findConjugatorInListP n g₁ g₂ candidates).cost O ≤
        K * (n + candidates.length + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  refine ⟨K₀ * 3 ^ K₀ + 2, fun n g₁ g₂ candidates => ?_⟩
  simp only [findConjugatorInListP, Prog.cost_bind, Prog.cost_pure', add_zero]
  set N := n + candidates.length + 2
  have hN1 : 1 ≤ N := by omega
  have hlen : (candidates.length + 1) * (n + 1) ≤ N ^ 2 := by
    have h1 : candidates.length + 1 ≤ N := by omega
    have h2 : n + 1 ≤ N := by omega
    calc (candidates.length + 1) * (n + 1) ≤ N * N := Nat.mul_le_mul h1 h2
      _ = N ^ 2 := by ring
  calc (stepsLinP ((candidates.length + 1) * (n + 1))).cost O
      ≤ (candidates.length + 1) * (n + 1) * (K₀ * 3 ^ K₀) := cost_stepsLinP hK₀ _
    _ ≤ N ^ 2 * (K₀ * 3 ^ K₀) := Nat.mul_le_mul_right _ hlen
    _ = (K₀ * 3 ^ K₀) * N ^ 2 := by ring
    _ ≤ (K₀ * 3 ^ K₀ + 2) * N ^ (K₀ * 3 ^ K₀ + 2) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hN1 (by omega))

/-- Specification of a block partition `B : List (List (Fin n))` stabilized by a list of generators. -/
def IsBlockSystemOf (B : List (List (Fin n))) (gens : List (Perm (Fin n))) : Prop :=
  (∀ i : Fin B.length, B[i] ≠ []) ∧
  (∀ x : Fin n, ∃! i : Fin B.length, x ∈ B[i]) ∧
  (∀ g ∈ gens, ∀ i : Fin B.length, ∃ j : Fin B.length, ∀ x ∈ B[i], g x ∈ B[j])

theorem induceOnBlocks_spec {B : List (List (Fin n))} {gens : List (Perm (Fin n))}
    (hB : IsBlockSystemOf B gens) {g : Perm (Fin n)} (hg : g ∈ gens) (i : Fin B.length) :
    ∀ x ∈ B[i], g x ∈ B[induceOnBlocks B g i] := by
  obtain ⟨hne, hpart, hstab⟩ := hB
  let BA := B.toArray
  let mapArr : Array (Fin B.length) := Array.ofFn fun i : Fin B.length =>
    match (BA[i.1]'(by simp [BA])).head? with
    | none => i
    | some x => ((List.finRange B.length).find? fun j =>
        decide (g x ∈ BA[j.1]'(by simp [BA]))).getD i
  let mapIdx : Fin B.length → Fin B.length := fun i => mapArr[i.1]'(by simp [mapArr])
  let invArr : Array (Fin B.length) := Array.ofFn fun j : Fin B.length =>
    ((List.finRange B.length).find? fun (i : Fin B.length) =>
      decide ((mapIdx i).1 = j.1)).getD j
  let invIdx : Fin B.length → Fin B.length := fun j => invArr[j.1]'(by simp [invArr])
  have hmapIdx_eq : ∀ k : Fin B.length, mapIdx k =
      match B[k].head? with
      | none => k
      | some x => ((List.finRange B.length).find? fun j => decide (g x ∈ B[j])).getD k := by
    intro k
    simp [mapIdx, mapArr, BA]
  have hinvIdx_eq : ∀ j : Fin B.length, invIdx j =
      ((List.finRange B.length).find? fun (k : Fin B.length) =>
        decide ((mapIdx k).1 = j.1)).getD j := by
    intro j
    simp [invIdx, invArr]
  have hmap : ∀ k : Fin B.length, ∀ x ∈ B[k], g x ∈ B[mapIdx k] := by
    intro k x hx
    obtain ⟨j, hj⟩ := hstab g hg k
    suffices hmj : mapIdx k = j by
      suffices ∀ r : Fin B.length, r = j → g x ∈ B[r] from this _ hmj
      rintro r rfl
      exact hj x hx
    rw [hmapIdx_eq k]
    cases hh : B[k].head? with
    | none => exact absurd (List.head?_eq_none_iff.1 hh) (hne k)
    | some x₀ =>
      have hx₀ : x₀ ∈ B[k] := List.mem_of_head? hh
      have hj0 : g x₀ ∈ B[j] := hj x₀ hx₀
      cases hf : (List.finRange B.length).find? fun r => decide (g x₀ ∈ B[r]) with
      | none =>
        have hnone := List.find?_eq_none.1 hf j (List.mem_finRange j)
        simp only [decide_eq_true_eq] at hnone
        exact absurd hj0 hnone
      | some j' =>
        have hj'mem : g x₀ ∈ B[j'] := by simpa using List.find?_some hf
        dsimp only
        rw [hf]
        exact (hpart (g x₀)).unique hj'mem hj0
  have hinj : Function.Injective mapIdx := by
    intro k₁ k₂ heq
    by_contra hk
    have hsurj : Function.Surjective mapIdx := by
      intro j
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (hne j)
      obtain ⟨k, hkmem, -⟩ := hpart (g⁻¹ y)
      refine ⟨k, ?_⟩
      have hgk : y ∈ B[mapIdx k] := by
        simpa using hmap k (g⁻¹ y) hkmem
      exact (hpart y).unique hgk hy
    have hbij := (Finite.injective_iff_surjective).2 hsurj
    exact hk (hbij heq)
  have hsurj : Function.Surjective mapIdx := (Finite.injective_iff_surjective).1 hinj
  have hright : ∀ j, mapIdx (invIdx j) = j := by
    intro j
    obtain ⟨i, rfl⟩ := hsurj j
    cases hf : (List.finRange B.length).find? fun (k : Fin B.length) =>
        decide ((mapIdx k).1 = (mapIdx i).1) with
    | none =>
      have := List.find?_eq_none.1 hf i (List.mem_finRange i)
      simp at this
    | some k =>
      have hk : mapIdx k = mapIdx i := Fin.ext (by simpa using List.find?_some hf)
      have hinv_eq : invIdx (mapIdx i) = k := by
        rw [hinvIdx_eq (mapIdx i), hf]
        rfl
      rw [hinv_eq, hk]
  have hleft : ∀ i, invIdx (mapIdx i) = i := fun i => hinj (hright (mapIdx i))
  have hokL : ((List.finRange B.length).all fun i => decide ((invIdx (mapIdx i)).1 = i.1)) = true :=
    List.all_eq_true.2 fun i _ => by simp [hleft i]
  have hokR : ((List.finRange B.length).all fun j => decide ((mapIdx (invIdx j)).1 = j.1)) = true :=
    List.all_eq_true.2 fun j _ => by simp [hright j]
  have hd : induceOnBlocks B g i = mapIdx i := by
    dsimp only [induceOnBlocks]
    split_ifs with h
    · exact normPerm_apply _ i
    · exact absurd ⟨hokL, hokR⟩ h
  suffices ∀ r : Fin B.length, r = mapIdx i → ∀ x ∈ B[i], g x ∈ B[r] from this _ hd
  rintro r rfl x hx
  exact hmap i x hx

theorem induceOnBlocksP_spec (O : GOracle) (B : List (List (Fin n)))
    (gens : List (Perm (Fin n))) (hB : IsBlockSystemOf B gens) :
    (induceOnBlocksP B gens).run O = gens.map (induceOnBlocks B) ∧
    (∀ g ∈ gens, ∀ i : Fin B.length, ∀ x ∈ B[i],
      g x ∈ B[induceOnBlocks B g i]) := by
  refine ⟨by simp [induceOnBlocksP], fun g hg i x hx => induceOnBlocks_spec hB hg i x hx⟩

theorem cost_induceOnBlocksP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ {n : ℕ} (B : List (List (Fin n))) (gens : List (Perm (Fin n))),
      (induceOnBlocksP B gens).cost O ≤
        K * (n + B.length + (B.map List.length).sum + gens.length + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  refine ⟨4 * (K₀ * 3 ^ K₀) + 3, fun {n} B gens => ?_⟩
  simp only [induceOnBlocksP, Prog.cost_bind, Prog.cost_pure', add_zero]
  set N := n + B.length + (B.map List.length).sum + gens.length + 2
  have hN1 : 1 ≤ N := by omega
  have hlen : gens.length * (B.length * (B.map List.length).sum + B.length * B.length + 1) + 1 ≤
      4 * N ^ 3 := by
    have hg : gens.length ≤ N := by omega
    have hb : B.length ≤ N := by omega
    have hs : (B.map List.length).sum ≤ N := by omega
    have hb1 : B.length * (B.map List.length).sum + B.length * B.length + 1 ≤ 3 * N ^ 2 := by
      have hmul1 : B.length * (B.map List.length).sum ≤ N * N := Nat.mul_le_mul hb hs
      have hmul2 : B.length * B.length ≤ N * N := Nat.mul_le_mul hb hb
      have h1N : 1 ≤ N * N := by nlinarith
      calc B.length * (B.map List.length).sum + B.length * B.length + 1
          ≤ N * N + N * N + N * N := by omega
        _ = 3 * N ^ 2 := by ring
    have h1N3 : 1 ≤ N ^ 3 := Nat.one_le_pow 3 N hN1
    calc gens.length * (B.length * (B.map List.length).sum + B.length * B.length + 1) + 1
        ≤ N * (3 * N ^ 2) + N ^ 3 := Nat.add_le_add (Nat.mul_le_mul hg hb1) h1N3
      _ = 4 * N ^ 3 := by ring
  calc (stepsLinP (gens.length * (B.length * (B.map List.length).sum + B.length * B.length + 1) + 1)).cost O
      ≤ (gens.length * (B.length * (B.map List.length).sum + B.length * B.length + 1) + 1) *
          (K₀ * 3 ^ K₀) := cost_stepsLinP hK₀ _
    _ ≤ 4 * N ^ 3 * (K₀ * 3 ^ K₀) := Nat.mul_le_mul_right _ hlen
    _ = 4 * (K₀ * 3 ^ K₀) * N ^ 3 := by ring
    _ ≤ (4 * (K₀ * 3 ^ K₀) + 3) * N ^ (4 * (K₀ * 3 ^ K₀) + 3) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hN1 (by omega))

theorem cost_induceOnBlocksP_of_blockSystem {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ {n : ℕ} (B : List (List (Fin n))) (gens : List (Perm (Fin n))),
      IsBlockSystemOf B gens → (∀ b ∈ B, b.Nodup) →
      (induceOnBlocksP B gens).cost O ≤ K * (n + gens.length + 2) ^ K := by
  obtain ⟨K, hK⟩ := cost_induceOnBlocksP hO
  refine ⟨K * 3 ^ K, fun {n} B gens hB hnd => ?_⟩
  have hsum_eq : (B.map List.length).sum = ∑ i : Fin B.length, B[i].length := by
    have hofn : B.map List.length = List.ofFn (fun i : Fin B.length => B[i].length) := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ => by simp
    rw [hofn, List.sum_ofFn]
  have hdisj : ∀ i j : Fin B.length, i ≠ j → Disjoint B[i].toFinset B[j].toFinset := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact hij ((hB.2.1 x).unique (List.mem_toFinset.1 hxi) (List.mem_toFinset.1 hxj))
  have hsum_le : (B.map List.length).sum ≤ n := by
    rw [hsum_eq]
    calc ∑ i : Fin B.length, B[i].length
        = ∑ i : Fin B.length, B[i].toFinset.card := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact (List.toFinset_card_of_nodup (hnd _ (List.getElem_mem ..))).symm
      _ = (Finset.univ.biUnion fun i : Fin B.length => B[i].toFinset).card :=
          (Finset.card_biUnion fun i _ j _ hij => hdisj i j hij).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := Finset.card_fin n
  have hlen_le : B.length ≤ n := by
    calc B.length = ∑ _i : Fin B.length, 1 := by simp
      _ ≤ ∑ i : Fin B.length, B[i].length :=
          Finset.sum_le_sum fun i _ => List.length_pos_of_ne_nil (hB.1 i)
      _ ≤ n := hsum_eq ▸ hsum_le
  refine (hK B gens).trans ?_
  have hbase : n + B.length + (B.map List.length).sum + gens.length + 2 ≤
      3 * (n + gens.length + 2) := by omega
  calc K * (n + B.length + (B.map List.length).sum + gens.length + 2) ^ K
      ≤ K * (3 * (n + gens.length + 2)) ^ K :=
        Nat.mul_le_mul_left K (Nat.pow_le_pow_left hbase K)
    _ = (K * 3 ^ K) * (n + gens.length + 2) ^ K := by rw [mul_pow]; ring
    _ ≤ (K * 3 ^ K) * (n + gens.length + 2) ^ (K * 3 ^ K) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
          (Nat.le_mul_of_pos_right K (by positivity)))

end PermUtils

/-! ## 3. Deterministic multilinear separation SLP (`d ∈ {2, 3, 4}` and general `d`) -/

section MultilinearSep

/-! ### Vandermonde tensor spanning and multilinear separation existence -/

theorem vandermonde_tuple_sep {n : ℕ} (α : Fin n → ℂ) (hα : Function.Injective α) :
    ∀ (d : ℕ) (c : (Fin d → Fin n) → ℂ), c ≠ 0 →
      ∃ e : Fin d → Fin n,
        ∑ u : Fin d → Fin n, c u * ∏ j : Fin d, (α (u j)) ^ (e j : ℕ) ≠ 0
  | 0, c, hne => by
    refine ⟨Fin.elim0, ?_⟩
    by_contra hz
    apply hne
    ext u
    have hu : u = default := Subsingleton.elim u default
    rw [hu]
    have h0 : Fin.elim0 = (default : Fin 0 → Fin n) := Subsingleton.elim _ _
    simpa [h0] using hz
  | d + 1, c, hne => by
    by_contra hall
    push Not at hall
    have hw0 : ∀ (e' : Fin d → Fin n) (i : Fin n),
        ∑ v : Fin d → Fin n, c (Fin.cons i v) * ∏ j : Fin d, (α (v j)) ^ (e' j : ℕ) = 0 := by
      intro e'
      let w : Fin n → ℂ := fun i =>
        ∑ v : Fin d → Fin n, c (Fin.cons i v) * ∏ j : Fin d, (α (v j)) ^ (e' j : ℕ)
      let V : Matrix (Fin n) (Fin n) ℂ := Matrix.vandermonde α
      have hmul : V.transpose.mulVec w = 0 := by
        ext k
        simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, V,
          Matrix.vandermonde_apply]
        have hsum := hall (Fin.cons k e')
        let eqv : (Fin n × (Fin d → Fin n)) ≃ (Fin (d + 1) → Fin n) :=
          ⟨fun p => Fin.cons p.1 p.2, fun u => (u 0, Fin.tail u),
            fun p => Prod.ext rfl (by simp), fun u => Fin.cons_self_tail u⟩
        have hs : ∑ u : Fin (d + 1) → Fin n,
              c u * ∏ j : Fin (d + 1), (α (u j)) ^ ((Fin.cons k e' : Fin (d + 1) → Fin n) j).1 =
            ∑ i : Fin n, (α i) ^ (k : ℕ) * w i := by
          rw [← Equiv.sum_comp eqv]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [w, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          simp only [eqv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
          ring
        rw [← hs]
        exact hsum
      have hdet : V.transpose.det ≠ 0 := by
        rw [Matrix.det_transpose, Matrix.det_vandermonde]
        refine Finset.prod_ne_zero_iff.2 fun i _ =>
          Finset.prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 (hα.ne ?_)
        exact ne_of_gt (Finset.mem_Ioi.1 hj)
      have hinv := Matrix.nonsing_inv_mul V.transpose (isUnit_iff_ne_zero.2 hdet)
      have hw : w = 0 := by
        calc w = (1 : Matrix (Fin n) (Fin n) ℂ).mulVec w := (Matrix.one_mulVec w).symm
          _ = (V.transpose⁻¹ * V.transpose).mulVec w := by rw [hinv]
          _ = V.transpose⁻¹.mulVec (V.transpose.mulVec w) := (Matrix.mulVec_mulVec w V.transpose⁻¹ V.transpose).symm
          _ = 0 := by rw [hmul, Matrix.mulVec_zero]
      intro i
      exact congrFun hw i
    apply hne
    ext u
    have hi : ∀ i : Fin n, (fun v : Fin d → Fin n => c (Fin.cons i v)) = 0 := by
      intro i
      by_contra hci
      obtain ⟨e', he'⟩ := vandermonde_tuple_sep α hα d (fun v => c (Fin.cons i v)) hci
      exact he' (hw0 e' i)
    have hcons : c (Fin.cons (u 0) (Fin.tail u)) = 0 := by
      have := congrFun (hi (u 0)) (Fin.tail u)
      simpa using this
    simpa [Fin.cons_self_tail] using hcons

theorem multilinear_sep_exists {n d : ℕ} (α : Fin n → ℂ) (hα : Function.Injective α)
    (S₁ S₂ : Finset (Fin d → Fin n)) (hne : S₁ ≠ S₂) :
    ∃ e : Fin d → Fin n,
      ∑ u ∈ S₁, ∏ j : Fin d, (α (u j)) ^ (e j : ℕ) ≠
        ∑ u ∈ S₂, ∏ j : Fin d, (α (u j)) ^ (e j : ℕ) := by
  let c : (Fin d → Fin n) → ℂ := fun u =>
    (if u ∈ S₁ then (1 : ℂ) else 0) - (if u ∈ S₂ then (1 : ℂ) else 0)
  have hc : c ≠ 0 := by
    intro hc0
    apply hne
    ext u
    have hu := congrFun hc0 u
    simp only [c, Pi.zero_apply] at hu
    by_cases h1 : u ∈ S₁ <;> by_cases h2 : u ∈ S₂ <;> simp [h1, h2] at hu ⊢
  obtain ⟨e, he⟩ := vandermonde_tuple_sep α hα d c hc
  refine ⟨e, ?_⟩
  have hdiff : ∑ u ∈ S₁, ∏ j : Fin d, (α (u j)) ^ (e j : ℕ) -
      ∑ u ∈ S₂, ∏ j : Fin d, (α (u j)) ^ (e j : ℕ) =
      ∑ u : Fin d → Fin n, c u * ∏ j : Fin d, (α (u j)) ^ (e j : ℕ) := by
    have hS1 : ∑ u ∈ S₁, ∏ j : Fin d, (α (u j)) ^ (e j : ℕ) =
        ∑ u : Fin d → Fin n,
          (if u ∈ S₁ then (1 : ℂ) else 0) * ∏ j : Fin d, (α (u j)) ^ (e j : ℕ) := by
      simp [ite_mul, Finset.sum_ite_mem]
    have hS2 : ∑ u ∈ S₂, ∏ j : Fin d, (α (u j)) ^ (e j : ℕ) =
        ∑ u : Fin d → Fin n,
          (if u ∈ S₂ then (1 : ℂ) else 0) * ∏ j : Fin d, (α (u j)) ^ (e j : ℕ) := by
      simp [ite_mul, Finset.sum_ite_mem]
    rw [hS1, hS2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [c, sub_mul]
  exact sub_ne_zero.1 (hdiff ▸ he)

/-! ### Computable multilinear `SExpr` and `SLP` builders (`d ∈ {2, 3, 4}` and general `d`) -/

/-- The `SExpr` for a single monomial `∏ j : Fin d, X_{u j} ^ (e j)`. -/
def monomTupleE (n d : ℕ) (e : Fin d → Fin n) (u : Fin d → Fin n) : SExpr n :=
  SExpr.prodE ((List.finRange d).map fun j => SExpr.powE (.var (u j)) (e j).1)

/-- The `SExpr` for the multilinear-type sum `∑ u ∈ S, ∏ j, X_{u j} ^ (e j)`. -/
def multilinearSumE (n d : ℕ) (e : Fin d → Fin n) (S : List (Fin d → Fin n)) : SExpr n :=
  SExpr.sumE (S.map (monomTupleE n d e))

/-- Compiled `SLP n` for `∑ u ∈ S, ∏ j, X_{u j} ^ (e j)`. -/
def multilinearSumSLP (n d : ℕ) (e : Fin d → Fin n) (S : List (Fin d → Fin n)) : SLP n :=
  (multilinearSumE n d e S).toSLP

/-- Linear combination of multilinear sums `∑ (lam, e) ∈ ws, lam * ∑ u ∈ S, ∏ j, X_{u j} ^ (e j)`. -/
def comboMultilinearE (n d : ℕ) (ws : List (ℤ × (Fin d → Fin n)))
    (S : List (Fin d → Fin n)) : SExpr n :=
  SExpr.sumE (ws.map fun p => SExpr.mul (.const p.1) (multilinearSumE n d p.2 S))

/-- Compiled `SLP n` for `comboMultilinearE`. -/
def comboMultilinearSLP (n d : ℕ) (ws : List (ℤ × (Fin d → Fin n)))
    (S : List (Fin d → Fin n)) : SLP n :=
  (comboMultilinearE n d ws S).toSLP

/-- Embed an ordered pair `(i, j)` into `Fin 2 → Fin n`. -/
def tuple2OfPair {n : ℕ} (p : Fin n × Fin n) : Fin 2 → Fin n := ![p.1, p.2]

/-- Embed an ordered triple `(i, j, k)` (as in `T_+`) into `Fin 3 → Fin n`. -/
def tuple3OfTriple {n : ℕ} (t : Fin n × Fin n × Fin n) : Fin 3 → Fin n := ![t.1, t.2.1, t.2.2]

/-- Embed an ordered quadruple `(i, j, k, l)` (as in `J_c`) into `Fin 4 → Fin n`. -/
def tuple4OfQuad {n : ℕ} (q : Fin n × Fin n × Fin n × Fin n) : Fin 4 → Fin n :=
  ![q.1, q.2.1, q.2.2.1, q.2.2.2]

/-- Ordered `2`-linear sum `∑ (i, j) ∈ S, X_i^{e₁} X_j^{e₂}` as `SLP n`. -/
def ordered2LinearSumSLP (n : ℕ) (e : Fin n × Fin n) (S : List (Fin n × Fin n)) : SLP n :=
  multilinearSumSLP n 2 ![e.1, e.2] (S.map tuple2OfPair)

/-- Ordered `3`-linear sum `∑ (i, j, k) ∈ T, X_i^{e₁} X_j^{e₂} X_k^{e₃}` (supporting `T_+`). -/
def ordered3LinearSumSLP (n : ℕ) (e : Fin n × Fin n × Fin n)
    (S : List (Fin n × Fin n × Fin n)) : SLP n :=
  multilinearSumSLP n 3 ![e.1, e.2.1, e.2.2] (S.map tuple3OfTriple)

/-- Ordered `4`-linear sum `∑ (i, j, k, l) ∈ J, X_i^{e₁} X_j^{e₂} X_k^{e₃} X_l^{e₄}` (supporting `J_c`). -/
def ordered4LinearSumSLP (n : ℕ) (e : Fin n × Fin n × Fin n × Fin n)
    (S : List (Fin n × Fin n × Fin n × Fin n)) : SLP n :=
  multilinearSumSLP n 4 ![e.1, e.2.1, e.2.2.1, e.2.2.2] (S.map tuple4OfQuad)

theorem eval_monomTupleE {R : Type*} [CommRing R] {n d : ℕ} (e u : Fin d → Fin n)
    (x : Fin n → R) :
    (monomTupleE n d e u).eval x = ∏ j : Fin d, (x (u j)) ^ (e j : ℕ) := by
  unfold monomTupleE
  rw [SExpr.eval_prodE, List.map_map]
  have hfn : (List.finRange d).map ((SExpr.eval x) ∘ fun j => SExpr.powE (.var (u j)) (e j).1) =
      List.ofFn fun j : Fin d => (x (u j)) ^ (e j : ℕ) := by
    rw [List.ofFn_eq_map]
    refine List.map_congr_left fun j _ => ?_
    simp [SExpr.eval_powE, SExpr.eval]
  rw [hfn, List.prod_ofFn]

theorem eval_multilinearSumSLP {R : Type*} [CommRing R] {n d : ℕ} (e : Fin d → Fin n)
    (S : List (Fin d → Fin n)) (x : Fin n → R) :
    (multilinearSumSLP n d e S).eval x =
      (S.map fun u => ∏ j : Fin d, (x (u j)) ^ (e j : ℕ)).sum := by
  unfold multilinearSumSLP multilinearSumE
  rw [SExpr.eval_toSLP, SExpr.eval_sumE, List.map_map]
  congr 1
  refine List.map_congr_left fun u _ => eval_monomTupleE e u x

theorem eval_comboMultilinearSLP {R : Type*} [CommRing R] {n d : ℕ}
    (ws : List (ℤ × (Fin d → Fin n))) (S : List (Fin d → Fin n)) (x : Fin n → R) :
    (comboMultilinearSLP n d ws S).eval x =
      (ws.map fun p => (p.1 : R) * (S.map fun u => ∏ j : Fin d, (x (u j)) ^ (p.2 j : ℕ)).sum).sum := by
  unfold comboMultilinearSLP comboMultilinearE
  rw [SExpr.eval_toSLP, SExpr.eval_sumE, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_def, SExpr.eval]
  have hev := eval_multilinearSumSLP p.2 S x
  unfold multilinearSumSLP at hev
  rw [SExpr.eval_toSLP] at hev
  rw [hev]

theorem eval_ordered2LinearSumSLP {R : Type*} [CommRing R] {n : ℕ}
    (e : Fin n × Fin n) (S : List (Fin n × Fin n)) (x : Fin n → R) :
    (ordered2LinearSumSLP n e S).eval x =
      (S.map fun p => x p.1 ^ (e.1 : ℕ) * x p.2 ^ (e.2 : ℕ)).sum := by
  unfold ordered2LinearSumSLP
  rw [eval_multilinearSumSLP, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp [tuple2OfPair, Fin.prod_univ_two]

theorem eval_ordered3LinearSumSLP {R : Type*} [CommRing R] {n : ℕ}
    (e : Fin n × Fin n × Fin n) (S : List (Fin n × Fin n × Fin n)) (x : Fin n → R) :
    (ordered3LinearSumSLP n e S).eval x =
      (S.map fun t => x t.1 ^ (e.1 : ℕ) * x t.2.1 ^ (e.2.1 : ℕ) * x t.2.2 ^ (e.2.2 : ℕ)).sum := by
  unfold ordered3LinearSumSLP
  rw [eval_multilinearSumSLP, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp [tuple3OfTriple, Fin.prod_univ_three, mul_assoc]

theorem eval_ordered4LinearSumSLP {R : Type*} [CommRing R] {n : ℕ}
    (e : Fin n × Fin n × Fin n × Fin n) (S : List (Fin n × Fin n × Fin n × Fin n)) (x : Fin n → R) :
    (ordered4LinearSumSLP n e S).eval x =
      (S.map fun q =>
        x q.1 ^ (e.1 : ℕ) * x q.2.1 ^ (e.2.1 : ℕ) *
          x q.2.2.1 ^ (e.2.2.1 : ℕ) * x q.2.2.2 ^ (e.2.2.2 : ℕ)).sum := by
  unfold ordered4LinearSumSLP
  rw [eval_multilinearSumSLP, List.map_map]
  congr 1
  refine List.map_congr_left fun q _ => ?_
  simp [tuple4OfQuad, Fin.prod_univ_four, mul_assoc]

theorem eval_multilinearSumSLP_nodup {R : Type*} [CommRing R] {n d : ℕ} (e : Fin d → Fin n)
    {S : List (Fin d → Fin n)} (hnd : S.Nodup) (x : Fin n → R) :
    (multilinearSumSLP n d e S).eval x =
      ∑ u ∈ S.toFinset, ∏ j : Fin d, (x (u j)) ^ (e j : ℕ) := by
  rw [eval_multilinearSumSLP]
  exact (List.sum_toFinset _ hnd).symm

theorem eval_comboMultilinearSLP_nodup {R : Type*} [CommRing R] {n d : ℕ}
    (ws : List (ℤ × (Fin d → Fin n))) {S : List (Fin d → Fin n)} (hnd : S.Nodup) (x : Fin n → R) :
    (comboMultilinearSLP n d ws S).eval x =
      (ws.map fun p => (p.1 : R) * ∑ u ∈ S.toFinset, ∏ j : Fin d, (x (u j)) ^ (p.2 j : ℕ)).sum := by
  rw [eval_comboMultilinearSLP]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  rw [List.sum_toFinset _ hnd]

/-! ### Galois invariance and SLP complexity bounds -/

/-- `S : List (Fin d → Fin n)` is stabilized as a finset by a permutation `π : Perm (Fin n)`. -/
def TupleSetStable {n d : ℕ} (S : List (Fin d → Fin n)) (π : Perm (Fin n)) : Prop :=
  ∀ u : Fin d → Fin n, u ∈ S ↔ (fun j => π (u j)) ∈ S

theorem eval_relabel_eq {R : Type*} [CommRing R] {n : ℕ} (P : SLP n) (π : Perm (Fin n))
    (x : Fin n → R) : (P.relabel π).eval x = P.eval fun i => x (π i) := by
  -- verify via SLP.eval definition (relabeling var indices evaluates at x ∘ π)
  unfold SLP.eval SLP.values SLP.relabel
  have hscan : ∀ (gs : List (SLPGate n)) (acc : List R),
      slpScan (fun vs g => g.eval x vs) (gs.map (SLPGate.relabel π)) acc =
        slpScan (fun vs g => g.eval (fun i => x (π i)) vs) gs acc := by
    intro gs
    induction gs with
    | nil => intro acc; rfl
    | cons g gs ih =>
      intro acc
      simp only [List.map_cons, slpScan_cons]
      have hg : (g.relabel π).eval x acc = g.eval (fun i => x (π i)) acc := by
        cases g <;> rfl
      rw [hg, ih]
  rw [hscan]

theorem slpVal_relabel_comboMultilinear {f : ℤ[X]} {ℓ : Labelling f} {d : ℕ}
    (ws : List (ℤ × (Fin d → Fin f.natDegree)))
    {S : List (Fin d → Fin f.natDegree)} (hnd : S.Nodup)
    (π : Perm (Fin f.natDegree)) (hstab : TupleSetStable S π) :
    slpVal ℓ ((comboMultilinearSLP f.natDegree d ws S).relabel π) =
      slpVal ℓ (comboMultilinearSLP f.natDegree d ws S) := by
  change ((comboMultilinearSLP f.natDegree d ws S).relabel π).eval (fun i => (ℓ i : ℂ)) =
    (comboMultilinearSLP f.natDegree d ws S).eval (fun i => (ℓ i : ℂ))
  rw [eval_relabel_eq, eval_comboMultilinearSLP_nodup ws hnd, eval_comboMultilinearSLP_nodup ws hnd]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  congr 1
  let eπ : (Fin d → Fin f.natDegree) ≃ (Fin d → Fin f.natDegree) :=
    ⟨fun u j => π (u j), fun u j => π⁻¹ (u j),
      fun u => funext fun j => π.symm_apply_apply (u j),
      fun u => funext fun j => π.apply_symm_apply (u j)⟩
  refine Finset.sum_bij (fun u _ => eπ u) ?_ ?_ ?_ ?_
  · intro u hu
    rw [List.mem_toFinset] at hu ⊢
    exact (hstab u).1 hu
  · intro u₁ _ u₂ _ h
    exact eπ.injective h
  · intro v hv
    rw [List.mem_toFinset] at hv
    refine ⟨eπ.symm v, List.mem_toFinset.2 ?_, eπ.apply_symm_apply v⟩
    have := (hstab (eπ.symm v)).2
    have heq : (fun j => π (eπ.symm v j)) = v := funext fun j => π.apply_symm_apply (v j)
    rw [heq] at this
    exact this hv
  · intro u _
    rfl

/-- A family `fam` of tuple lists is permuted (as finsets) by `π : Perm (Fin n)`. -/
def TupleFamilyStable {n d : ℕ} (fam : List (List (Fin d → Fin n))) (π : Perm (Fin n)) : Prop :=
  ∀ S ∈ fam, ∃ S' ∈ fam, ∀ u : Fin d → Fin n, u ∈ S ↔ (fun j => π (u j)) ∈ S'

theorem slpVal_relabel_comboMultilinear_map {f : ℤ[X]} {ℓ : Labelling f} {d : ℕ}
    (ws : List (ℤ × (Fin d → Fin f.natDegree)))
    {S S' : List (Fin d → Fin f.natDegree)} (hnd : S.Nodup) (hnd' : S'.Nodup)
    (π : Perm (Fin f.natDegree))
    (hmap : ∀ u : Fin d → Fin f.natDegree, u ∈ S ↔ (fun j => π (u j)) ∈ S') :
    slpVal ℓ ((comboMultilinearSLP f.natDegree d ws S).relabel π) =
      slpVal ℓ (comboMultilinearSLP f.natDegree d ws S') := by
  change ((comboMultilinearSLP f.natDegree d ws S).relabel π).eval (fun i => (ℓ i : ℂ)) =
    (comboMultilinearSLP f.natDegree d ws S').eval (fun i => (ℓ i : ℂ))
  rw [eval_relabel_eq, eval_comboMultilinearSLP_nodup ws hnd, eval_comboMultilinearSLP_nodup ws hnd']
  congr 1
  refine List.map_congr_left fun p _ => ?_
  congr 1
  let eπ : (Fin d → Fin f.natDegree) ≃ (Fin d → Fin f.natDegree) :=
    ⟨fun u j => π (u j), fun u j => π⁻¹ (u j),
      fun u => funext fun j => π.symm_apply_apply (u j),
      fun u => funext fun j => π.apply_symm_apply (u j)⟩
  refine Finset.sum_bij (fun u _ => eπ u) ?_ ?_ ?_ ?_
  · intro u hu
    rw [List.mem_toFinset] at hu ⊢
    exact (hmap u).1 hu
  · intro u₁ _ u₂ _ h
    exact eπ.injective h
  · intro v hv
    rw [List.mem_toFinset] at hv
    refine ⟨eπ.symm v, List.mem_toFinset.2 ?_, eπ.apply_symm_apply v⟩
    have := (hmap (eπ.symm v)).2
    have heq : (fun j => π (eπ.symm v j)) = v := funext fun j => π.apply_symm_apply (v j)
    rw [heq] at this
    exact this hv
  · intro u _
    rfl

theorem bitLen_le_natAbs_add_one (z : ℤ) : bitLen z ≤ z.natAbs + 1 := by
  unfold bitLen
  have : z.natAbs.size ≤ z.natAbs := Nat.size_le.2 (Nat.lt_two_pow_self (n := z.natAbs))
  omega

theorem nodes_monomTupleE_le {n d : ℕ} (e u : Fin d → Fin n) :
    (monomTupleE n d e u).nodes ≤ d * (2 * n + 2) + 1 := by
  unfold monomTupleE
  rw [SExpr.nodes_prodE]
  have h1 : ∀ x ∈ (List.finRange d).map fun j => SExpr.powE (.var (u j)) (e j).1,
      x.nodes + 1 ≤ 2 * n + 2 := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    rw [SExpr.nodes_powE]
    simp only [SExpr.nodes]
    have hj : (e j).1 ≤ n := Nat.le_of_lt (e j).2
    omega
  have hs := SExpr.sum_map_le ((List.finRange d).map fun j => SExpr.powE (.var (u j)) (e j).1)
    (fun x => x.nodes + 1) (2 * n + 2) h1
  simp only [List.length_map, List.length_finRange] at hs
  omega

theorem cbits_monomTupleE_le {n d : ℕ} (e u : Fin d → Fin n) :
    (monomTupleE n d e u).cbits ≤ 2 * d + 2 := by
  unfold monomTupleE
  rw [SExpr.cbits_prodE]
  have h1 : ∀ x ∈ (List.finRange d).map fun j => SExpr.powE (.var (u j)) (e j).1,
      x.cbits ≤ 2 := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    rw [SExpr.cbits_powE]
    simp [SExpr.cbits]
  have hs := SExpr.sum_map_le ((List.finRange d).map fun j => SExpr.powE (.var (u j)) (e j).1)
    SExpr.cbits 2 h1
  simp only [List.length_map, List.length_finRange] at hs
  omega

theorem tdeg_monomTupleE_le {n d : ℕ} (e u : Fin d → Fin n) :
    (monomTupleE n d e u).tdeg ≤ d * (n + 1) + 1 := by
  unfold monomTupleE
  rw [SExpr.tdeg_prodE]
  have h1 : ∀ x ∈ (List.finRange d).map fun j => SExpr.powE (.var (u j)) (e j).1,
      x.tdeg ≤ n + 1 := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    rw [SExpr.tdeg_powE]
    simp only [SExpr.tdeg]
    have hj : (e j).1 ≤ n := Nat.le_of_lt (e j).2
    omega
  have hs := SExpr.sum_map_le ((List.finRange d).map fun j => SExpr.powE (.var (u j)) (e j).1)
    SExpr.tdeg (n + 1) h1
  simp only [List.length_map, List.length_finRange] at hs
  omega

theorem size_comboMultilinearSLP_le {n d : ℕ} (ws : List (ℤ × (Fin d → Fin n)))
    (S : List (Fin d → Fin n)) (W : ℕ) (hW : ∀ p ∈ ws, p.1.natAbs ≤ W) :
    (comboMultilinearSLP n d ws S).size ≤
      ws.length * (S.length * (d * (2 * n + 4) + 5) + W + 7) + 2 := by
  unfold comboMultilinearSLP comboMultilinearE
  rw [SExpr.size_toSLP, SExpr.nodes_sumE, SExpr.cbits_sumE]
  have hn : ∀ x ∈ ws.map (fun p => SExpr.mul (.const p.1) (multilinearSumE n d p.2 S)),
      x.nodes + 1 ≤ S.length * (d * (2 * n + 2) + 2) + 5 := by
    intro x hx
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    simp only [SExpr.nodes, multilinearSumE, SExpr.nodes_sumE]
    have hm := SExpr.sum_map_le (S.map (monomTupleE n d p.2)) (fun (y : SExpr n) => y.nodes + 1)
      (d * (2 * n + 2) + 2) fun y hy => by
        obtain ⟨u, -, rfl⟩ := List.mem_map.1 hy
        have := nodes_monomTupleE_le p.2 u
        omega
    rw [List.length_map] at hm
    omega
  have hc : ∀ x ∈ ws.map (fun p => SExpr.mul (.const p.1) (multilinearSumE n d p.2 S)),
      x.cbits ≤ S.length * (2 * d + 2) + (W + 2) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    simp only [SExpr.cbits, multilinearSumE, SExpr.cbits_sumE]
    have hm := SExpr.sum_map_le (S.map (monomTupleE n d p.2)) SExpr.cbits (2 * d + 2) fun y hy => by
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hy
      exact cbits_monomTupleE_le p.2 u
    rw [List.length_map] at hm
    have hbl : bitLen p.1 ≤ W + 1 := (bitLen_le_natAbs_add_one p.1).trans (by have := hW p hp; omega)
    omega
  have hns := SExpr.sum_map_le _ (fun (y : SExpr n) => y.nodes + 1)
    (S.length * (d * (2 * n + 2) + 2) + 5) hn
  have hcs := SExpr.sum_map_le _ SExpr.cbits (S.length * (2 * d + 2) + (W + 2)) hc
  rw [List.length_map] at hns hcs
  have hlin : (S.length * (d * (2 * n + 2) + 2) + 5) + (S.length * (2 * d + 2) + (W + 2)) =
      S.length * (d * (2 * n + 4) + 4) + W + 7 := by ring
  have hlin2 : S.length * (d * (2 * n + 4) + 4) + W + 7 ≤
      S.length * (d * (2 * n + 4) + 5) + W + 7 := by
    have : S.length * (d * (2 * n + 4) + 4) ≤ S.length * (d * (2 * n + 4) + 5) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  calc _ ≤ ws.length * (S.length * (d * (2 * n + 2) + 2) + 5) + 1 +
        (ws.length * (S.length * (2 * d + 2) + (W + 2)) + 1) := by omega
    _ = ws.length * ((S.length * (d * (2 * n + 2) + 2) + 5) +
        (S.length * (2 * d + 2) + (W + 2))) + 2 := by ring
    _ = ws.length * (S.length * (d * (2 * n + 4) + 4) + W + 7) + 2 := by rw [hlin]
    _ ≤ ws.length * (S.length * (d * (2 * n + 4) + 5) + W + 7) + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hlin2) 2

theorem deg_comboMultilinearSLP_le {n d : ℕ} (ws : List (ℤ × (Fin d → Fin n)))
    (S : List (Fin d → Fin n)) :
    (comboMultilinearSLP n d ws S).deg ≤ d * (n + 1) + S.length + ws.length + 4 := by
  refine (SExpr.deg_toSLP_le _).trans ?_
  unfold comboMultilinearE
  have hd : ∀ x ∈ ws.map (fun p => SExpr.mul (.const p.1) (multilinearSumE n d p.2 S)),
      x.tdeg ≤ d * (n + 1) + S.length + 3 := by
    intro x hx
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    simp only [SExpr.tdeg, multilinearSumE]
    have hsm := SExpr.tdeg_sumE_le (S.map (monomTupleE n d p.2)) (d * (n + 1) + 1) fun y hy => by
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hy
      exact tdeg_monomTupleE_le p.2 u
    rw [List.length_map] at hsm
    omega
  have htop := SExpr.tdeg_sumE_le _ (d * (n + 1) + S.length + 3) hd
  rw [List.length_map] at htop
  omega

/-- Deterministic polynomial bound on `slpΔ (comboMultilinearSLP n d ws S)` given
`ws.length ≤ M`, weights `|lam| ≤ M + 1`, and `S.length ≤ L`. -/
def comboMaxΔ (n d M L : ℕ) : ℕ :=
  let sB := M * (L * (d * (2 * n + 4) + 5) + (M + 1) + 7) + 2
  let dB := d * (n + 1) + L + M + 4
  (sB + 1) ^ 2 * (dB + 1) + 1

theorem slpΔ_comboMultilinearSLP_le {n d M L : ℕ} (ws : List (ℤ × (Fin d → Fin n)))
    (S : List (Fin d → Fin n)) (hM : ws.length ≤ M) (hL : S.length ≤ L)
    (hW : ∀ p ∈ ws, p.1.natAbs ≤ M + 1) :
    slpΔ (comboMultilinearSLP n d ws S) ≤ comboMaxΔ n d M L := by
  unfold slpΔ comboMaxΔ
  dsimp only
  have hs := size_comboMultilinearSLP_le ws S (M + 1) hW
  have hd := deg_comboMultilinearSLP_le ws S
  have hs' : (comboMultilinearSLP n d ws S).size ≤
      M * (L * (d * (2 * n + 4) + 5) + (M + 1) + 7) + 2 := by
    refine hs.trans ?_
    exact Nat.add_le_add_right (Nat.mul_le_mul hM (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ hL) _) _)) _
  have hd' : (comboMultilinearSLP n d ws S).deg ≤ d * (n + 1) + L + M + 4 := by omega
  gcongr

theorem slpΔ_multilinearSumSLP_le {n d M L : ℕ} (e : Fin d → Fin n)
    (S : List (Fin d → Fin n)) (hL : S.length ≤ L) :
    slpΔ (multilinearSumSLP n d e S) ≤ comboMaxΔ n d (M + 1) L := by
  unfold slpΔ comboMaxΔ multilinearSumSLP multilinearSumE
  dsimp only
  have hs : ((SExpr.sumE (S.map (monomTupleE n d e))).toSLP).size ≤
      (M + 1) * (L * (d * (2 * n + 4) + 5) + (M + 1 + 1) + 7) + 2 := by
    rw [SExpr.size_toSLP, SExpr.nodes_sumE, SExpr.cbits_sumE]
    have hn := SExpr.sum_map_le (S.map (monomTupleE n d e)) (fun (y : SExpr n) => y.nodes + 1)
      (d * (2 * n + 2) + 2) fun y hy => by
        obtain ⟨u, -, rfl⟩ := List.mem_map.1 hy
        have := nodes_monomTupleE_le e u
        omega
    have hc := SExpr.sum_map_le (S.map (monomTupleE n d e)) SExpr.cbits (2 * d + 2) fun y hy => by
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hy
      exact cbits_monomTupleE_le e u
    rw [List.length_map] at hn hc
    have hsum : S.length * (d * (2 * n + 2) + 2) + 1 + (S.length * (2 * d + 2) + 1) ≤
        1 * (L * (d * (2 * n + 4) + 5) + (M + 1 + 1) + 7) + 2 := by
      have h1 : S.length * (d * (2 * n + 2) + 2) + S.length * (2 * d + 2) =
          S.length * (d * (2 * n + 4) + 4) := by ring
      have h2 : S.length * (d * (2 * n + 4) + 4) ≤ L * (d * (2 * n + 4) + 5) :=
        Nat.mul_le_mul hL (by omega)
      omega
    have hmul : 1 * (L * (d * (2 * n + 4) + 5) + (M + 1 + 1) + 7) ≤
        (M + 1) * (L * (d * (2 * n + 4) + 5) + (M + 1 + 1) + 7) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hd : ((SExpr.sumE (S.map (monomTupleE n d e))).toSLP).deg ≤
      d * (n + 1) + L + (M + 1) + 4 := by
    refine (SExpr.deg_toSLP_le _).trans ?_
    have hsm := SExpr.tdeg_sumE_le (S.map (monomTupleE n d e)) (d * (n + 1) + 1) fun y hy => by
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hy
      exact tdeg_monomTupleE_le e u
    rw [List.length_map] at hsm
    omega
  gcongr

/-- Tree depth of an `SExpr` (matching `SLPGate.depth`). -/
def _root_.GaloisGroups.E2E.SExpr.tdepth {n : ℕ} : SExpr n → ℕ
  | .const _ => 0
  | .var _ => 0
  | .add a b => max a.tdepth b.tdepth + 1
  | .sub a b => max a.tdepth b.tdepth + 1
  | .mul a b => max a.tdepth b.tdepth + 1

theorem depth_toSLP_le {n : ℕ} (e : SExpr n) : e.toSLP.depth ≤ e.tdepth := by
  obtain ⟨ws, hw, hscan, -, -, hle⟩ := SExpr.scan_emit (0 : ℕ) (fun ds g => g.depth ds)
    (fun _ => 0) (fun _ => 0) (fun a b => max a b + 1) (fun a b => max a b + 1)
    (fun a b => max a b + 1)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    SExpr.tdepth (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (· ≤ ·) le_refl (fun w x y h => by rcases h with h | h <;> omega)
    (fun w x y h => by rcases h with h | h <;> omega)
    (fun w x y h => by rcases h with h | h <;> omega)
    e []
  unfold SLP.depth SLP.depths SExpr.toSLP
  simp only [List.length_nil] at hscan
  rw [hscan, List.nil_append]
  clear hscan hw
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldr_cons]
    exact max_le (hle w List.mem_cons_self) (ih fun v hv => hle v (List.mem_cons_of_mem _ hv))

theorem tdepth_powE {n : ℕ} (e : SExpr n) : ∀ j : ℕ, (SExpr.powE e j).tdepth ≤ j + e.tdepth
  | 0 => by simp [SExpr.powE, SExpr.tdepth]
  | j + 1 => by
    simp only [SExpr.powE, SExpr.tdepth]
    have ih := tdepth_powE e j
    omega

theorem tdepth_prodE_le {n : ℕ} (l : List (SExpr n)) (D : ℕ) (hD : ∀ e ∈ l, e.tdepth ≤ D) :
    (SExpr.prodE l).tdepth ≤ D + l.length := by
  induction l with
  | nil => simp [SExpr.prodE, SExpr.tdepth]
  | cons e l ih =>
    simp only [SExpr.prodE, SExpr.tdepth, List.length_cons]
    have h1 := hD e List.mem_cons_self
    have h2 := ih fun e' he' => hD e' (List.mem_cons_of_mem _ he')
    omega

theorem tdepth_sumE_le {n : ℕ} (l : List (SExpr n)) (D : ℕ) (hD : ∀ e ∈ l, e.tdepth ≤ D) :
    (SExpr.sumE l).tdepth ≤ D + l.length := by
  induction l with
  | nil => simp [SExpr.sumE, SExpr.tdepth]
  | cons e l ih =>
    simp only [SExpr.sumE, SExpr.tdepth, List.length_cons]
    have h1 := hD e List.mem_cons_self
    have h2 := ih fun e' he' => hD e' (List.mem_cons_of_mem _ he')
    omega

theorem tdepth_monomTupleE_le {n d : ℕ} (e u : Fin d → Fin n) :
    (monomTupleE n d e u).tdepth ≤ d + n := by
  unfold monomTupleE
  have h1 : ∀ x ∈ (List.finRange d).map fun j => SExpr.powE (.var (u j)) (e j).1,
      x.tdepth ≤ n := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    have h2 := tdepth_powE (SExpr.var (u j)) (e j).1
    simp only [SExpr.tdepth, Nat.add_zero] at h2
    exact h2.trans (Nat.le_of_lt (e j).2)
  have hp := tdepth_prodE_le _ n h1
  simp only [List.length_map, List.length_finRange] at hp
  omega

theorem depth_multilinearSumSLP_le {n d : ℕ} (e : Fin d → Fin n) (S : List (Fin d → Fin n)) :
    (multilinearSumSLP n d e S).depth ≤ S.length + d + n + 1 := by
  refine (depth_toSLP_le _).trans ?_
  unfold multilinearSumE
  have h1 := tdepth_sumE_le (S.map (monomTupleE n d e)) (d + n) fun y hy => by
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hy
    exact tdepth_monomTupleE_le e u
  rw [List.length_map] at h1
  omega

theorem depth_comboMultilinearSLP_le {n d : ℕ} (ws : List (ℤ × (Fin d → Fin n)))
    (S : List (Fin d → Fin n)) :
    (comboMultilinearSLP n d ws S).depth ≤ ws.length + S.length + d + n + 1 := by
  refine (depth_toSLP_le _).trans ?_
  unfold comboMultilinearE
  have h1 := tdepth_sumE_le (ws.map fun p => SExpr.mul (.const p.1) (multilinearSumE n d p.2 S))
    (S.length + d + n + 1) fun y hy => by
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hy
      simp only [SExpr.tdepth, multilinearSumE]
      have h2 := tdepth_sumE_le (S.map (monomTupleE n d p.2)) (d + n) fun z hz => by
        obtain ⟨u, -, rfl⟩ := List.mem_map.1 hz
        exact tdepth_monomTupleE_le p.2 u
      rw [List.length_map] at h2
      omega
  rw [List.length_map] at h1
  omega

theorem const_mem_emit_iff {n : ℕ} (e : SExpr n) (off : ℕ) (c : ℤ) :
    SLPGate.const c ∈ e.emit off ↔ SLPGate.const c ∈ e.emit 0 := by
  induction e generalizing off with
  | const c' => simp [SExpr.emit]
  | var i => simp [SExpr.emit]
  | add a b iha ihb =>
    simp only [SExpr.emit, List.mem_append, List.mem_singleton]
    constructor <;> rintro ((h | h) | h)
    · exact Or.inl (Or.inl ((iha off).1 h))
    · exact Or.inl (Or.inr ((ihb (0 + (a.emit 0).length)).2 ((ihb _).1 h)))
    · cases h
    · exact Or.inl (Or.inl ((iha off).2 h))
    · exact Or.inl (Or.inr ((ihb (off + (a.emit off).length)).2 ((ihb _).1 h)))
    · cases h
  | sub a b iha ihb =>
    simp only [SExpr.emit, List.mem_append, List.mem_singleton]
    constructor <;> rintro ((h | h) | h)
    · exact Or.inl (Or.inl ((iha off).1 h))
    · exact Or.inl (Or.inr ((ihb (0 + (a.emit 0).length)).2 ((ihb _).1 h)))
    · cases h
    · exact Or.inl (Or.inl ((iha off).2 h))
    · exact Or.inl (Or.inr ((ihb (off + (a.emit off).length)).2 ((ihb _).1 h)))
    · cases h
  | mul a b iha ihb =>
    simp only [SExpr.emit, List.mem_append, List.mem_singleton]
    constructor <;> rintro ((h | h) | h)
    · exact Or.inl (Or.inl ((iha off).1 h))
    · exact Or.inl (Or.inr ((ihb (0 + (a.emit 0).length)).2 ((ihb _).1 h)))
    · cases h
    · exact Or.inl (Or.inl ((iha off).2 h))
    · exact Or.inl (Or.inr ((ihb (off + (a.emit off).length)).2 ((ihb _).1 h)))
    · cases h

theorem const_mem_emit_powE {n : ℕ} (e : SExpr n) (j off : ℕ) (c : ℤ) :
    SLPGate.const c ∈ (SExpr.powE e j).emit off → c = 1 ∨ SLPGate.const c ∈ e.emit 0 := by
  induction j generalizing off with
  | zero =>
    simp only [SExpr.powE, SExpr.emit, List.mem_singleton, SLPGate.const.injEq]
    intro h
    exact Or.inl h
  | succ j ih =>
    intro h
    simp only [SExpr.powE, SExpr.emit, List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | h
    · exact Or.inr ((const_mem_emit_iff e off c).1 h)
    · exact ih _ h
    · cases h

theorem const_mem_emit_prodE {n : ℕ} (l : List (SExpr n)) (off : ℕ) (c : ℤ) :
    SLPGate.const c ∈ (SExpr.prodE l).emit off → c = 1 ∨ ∃ e ∈ l, SLPGate.const c ∈ e.emit 0 := by
  induction l generalizing off with
  | nil =>
    simp only [SExpr.prodE, SExpr.emit, List.mem_singleton, SLPGate.const.injEq]
    intro h
    exact Or.inl h
  | cons e l ih =>
    intro h
    simp only [SExpr.prodE, SExpr.emit, List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | h
    · exact Or.inr ⟨e, List.mem_cons_self, (const_mem_emit_iff e off c).1 h⟩
    · rcases ih _ h with rfl | ⟨e', he', hc⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hc⟩
    · cases h

theorem const_mem_emit_sumE {n : ℕ} (l : List (SExpr n)) (off : ℕ) (c : ℤ) :
    SLPGate.const c ∈ (SExpr.sumE l).emit off → c = 0 ∨ ∃ e ∈ l, SLPGate.const c ∈ e.emit 0 := by
  induction l generalizing off with
  | nil =>
    simp only [SExpr.sumE, SExpr.emit, List.mem_singleton, SLPGate.const.injEq]
    intro h
    exact Or.inl h
  | cons e l ih =>
    intro h
    simp only [SExpr.sumE, SExpr.emit, List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | h
    · exact Or.inr ⟨e, List.mem_cons_self, (const_mem_emit_iff e off c).1 h⟩
    · rcases ih _ h with rfl | ⟨e', he', hc⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hc⟩
    · cases h

theorem const_mem_multilinearSumSLP {n d : ℕ} (e : Fin d → Fin n) (S : List (Fin d → Fin n)) (c : ℤ)
    (hc : SLPGate.const c ∈ (multilinearSumSLP n d e S).gates) : c = 0 ∨ c = 1 := by
  unfold multilinearSumSLP multilinearSumE SExpr.toSLP at hc
  rcases const_mem_emit_sumE _ 0 c hc with rfl | ⟨y, hy, hc'⟩
  · exact Or.inl rfl
  · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hy
    unfold monomTupleE at hc'
    rcases const_mem_emit_prodE _ 0 c hc' with rfl | ⟨z, hz, hc''⟩
    · exact Or.inr rfl
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hz
      rcases const_mem_emit_powE _ _ 0 c hc'' with rfl | hvar
      · exact Or.inr rfl
      · simp [SExpr.emit] at hvar

theorem const_mem_comboMultilinearSLP {n d : ℕ} (ws : List (ℤ × (Fin d → Fin n)))
    (S : List (Fin d → Fin n)) (c : ℤ)
    (hc : SLPGate.const c ∈ (comboMultilinearSLP n d ws S).gates) :
    c = 0 ∨ c = 1 ∨ ∃ p ∈ ws, c = p.1 := by
  unfold comboMultilinearSLP comboMultilinearE SExpr.toSLP at hc
  rcases const_mem_emit_sumE _ 0 c hc with rfl | ⟨y, hy, hc'⟩
  · exact Or.inl rfl
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    simp only [SExpr.emit, List.mem_append, List.mem_singleton] at hc'
    rcases hc' with (h1 | h2) | h3
    · simp only [SLPGate.const.injEq] at h1
      exact Or.inr (Or.inr ⟨p, hp, h1⟩)
    · have h2' : SLPGate.const c ∈ (multilinearSumSLP n d p.2 S).gates :=
        (const_mem_emit_iff _ _ c).1 h2
      rcases const_mem_multilinearSumSLP p.2 S c h2' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · cases h3

/-- Tight value exponent for `comboMultilinearSLP` and `multilinearSumSLP`. -/
def comboValExp (n d M W L s : ℕ) : ℕ :=
  Nat.size M + Nat.size W + Nat.size L + s * d * (n - 1)

/-- Tight error exponent for `comboMultilinearSLP` and `multilinearSumSLP`. -/
def comboErrExp (n d M W L s : ℕ) : ℕ :=
  let cExp := max (s + 1) (max 2 (bitLen (W : ℤ)))
  let degB := d * (n + 1) + L + M + 4
  let depthB := M + L + d + n + 1
  depthB * (2 + cExp * degB) + 1

theorem norm_eval_comboMultilinearSLP_le {n d M W L s : ℕ}
    (ws : List (ℤ × (Fin d → Fin n))) (S : List (Fin d → Fin n))
    (hM : ws.length ≤ M) (hW : ∀ p ∈ ws, p.1.natAbs ≤ W) (hL : S.length ≤ L)
    (x : Fin n → ℂ) (hx : ∀ i, ‖x i‖ ≤ 2 ^ s) :
    ‖(comboMultilinearSLP n d ws S).eval x‖ ≤ 2 ^ comboValExp n d M W L s := by
  have norm_list_sum_le : ∀ l : List ℂ, ‖l.sum‖ ≤ (l.map norm).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.sum_cons, List.map_cons]
      exact (norm_add_le _ _).trans (by linarith)
  rw [eval_comboMultilinearSLP]
  have hmon : ∀ (e u : Fin d → Fin n),
      ‖∏ j : Fin d, x (u j) ^ (e j : ℕ)‖ ≤ (2 : ℝ) ^ (s * d * (n - 1)) := by
    intro e u
    refine (Finset.norm_prod_le Finset.univ fun j => x (u j) ^ (e j : ℕ)).trans ?_
    have hterm : ∀ j : Fin d, ‖x (u j) ^ (e j : ℕ)‖ ≤ (2 : ℝ) ^ (s * (n - 1)) := fun j => by
      rw [norm_pow]
      have h1 : ‖x (u j)‖ ^ (e j : ℕ) ≤ ((2 : ℝ) ^ s) ^ (e j : ℕ) :=
        pow_le_pow_left₀ (norm_nonneg _) (hx (u j)) _
      have h2 : ((2 : ℝ) ^ s) ^ (e j : ℕ) = (2 : ℝ) ^ (s * (e j : ℕ)) := by rw [← pow_mul]
      have h3 : (e j : ℕ) ≤ n - 1 := Nat.le_pred_of_lt (e j).2
      exact (h1.trans_eq h2).trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left s h3))
    have hprod_le : ∏ j : Fin d, ‖x (u j) ^ (e j : ℕ)‖ ≤ ∏ _j : Fin d, (2 : ℝ) ^ (s * (n - 1)) := by
      gcongr with j
      exact hterm j
    refine hprod_le.trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    exact le_of_eq (congrArg ((2 : ℝ) ^ ·) (by ring))
  have hS : ∀ (e : Fin d → Fin n),
      ‖(S.map fun u => ∏ j : Fin d, x (u j) ^ (e j : ℕ)).sum‖ ≤
        (2 : ℝ) ^ (Nat.size L + s * d * (n - 1)) := by
    intro e
    refine (norm_list_sum_le _).trans ?_
    have hmap : ((S.map fun u => ∏ j : Fin d, x (u j) ^ (e j : ℕ)).map norm).sum ≤
        S.length * (2 : ℝ) ^ (s * d * (n - 1)) := by
      have hle := List.sum_le_length_nsmul
        ((S.map fun u => ∏ j : Fin d, x (u j) ^ (e j : ℕ)).map norm)
        ((2 : ℝ) ^ (s * d * (n - 1))) fun r hr => by
          rw [List.mem_map] at hr
          obtain ⟨z, hz, hzr⟩ := hr
          subst hzr
          obtain ⟨u, -, rfl⟩ := List.mem_map.1 hz
          exact hmon e u
      simpa [List.length_map, nsmul_eq_mul] using hle
    have hL2 : (S.length : ℝ) ≤ (2 : ℝ) ^ Nat.size L := by
      have : S.length ≤ 2 ^ Nat.size L := hL.trans (Nat.lt_size_self L).le
      exact_mod_cast this
    refine hmap.trans ?_
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right hL2 (by positivity)
  refine (norm_list_sum_le _).trans ?_
  have hws : ((ws.map fun p => (p.1 : ℂ) *
        (S.map fun u => ∏ j : Fin d, x (u j) ^ (p.2 j : ℕ)).sum).map norm).sum ≤
      ws.length * (2 : ℝ) ^ (Nat.size W + Nat.size L + s * d * (n - 1)) := by
    have hle := List.sum_le_length_nsmul
      ((ws.map fun p => (p.1 : ℂ) *
        (S.map fun u => ∏ j : Fin d, x (u j) ^ (p.2 j : ℕ)).sum).map norm)
      ((2 : ℝ) ^ (Nat.size W + Nat.size L + s * d * (n - 1))) fun r hr => by
        rw [List.mem_map] at hr
        obtain ⟨z, hz, hzr⟩ := hr
        subst hzr
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
        rw [norm_mul, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have hW2 : (p.1.natAbs : ℝ) ≤ (2 : ℝ) ^ Nat.size W := by
          have : p.1.natAbs ≤ 2 ^ Nat.size W := (hW p hp).trans (Nat.lt_size_self W).le
          exact_mod_cast this
        calc (p.1.natAbs : ℝ) * ‖(S.map fun u => ∏ j : Fin d, x (u j) ^ (p.2 j : ℕ)).sum‖
            ≤ (2 : ℝ) ^ Nat.size W * (2 : ℝ) ^ (Nat.size L + s * d * (n - 1)) :=
              mul_le_mul hW2 (hS p.2) (norm_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (Nat.size W + Nat.size L + s * d * (n - 1)) := by rw [← pow_add, add_assoc]
    simpa [List.length_map, nsmul_eq_mul] using hle
  have hM2 : (ws.length : ℝ) ≤ (2 : ℝ) ^ Nat.size M := by
    have : ws.length ≤ 2 ^ Nat.size M := hM.trans (Nat.lt_size_self M).le
    exact_mod_cast this
  refine hws.trans ?_
  calc (ws.length : ℝ) * (2 : ℝ) ^ (Nat.size W + Nat.size L + s * d * (n - 1))
      ≤ (2 : ℝ) ^ Nat.size M * (2 : ℝ) ^ (Nat.size W + Nat.size L + s * d * (n - 1)) :=
        mul_le_mul_of_nonneg_right hM2 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
    _ = (2 : ℝ) ^ comboValExp n d M W L s := by
        rw [← pow_add]
        congr 1
        unfold comboValExp
        omega

theorem norm_eval_multilinearSumSLP_le {n d M W L s : ℕ}
    (e : Fin d → Fin n) (S : List (Fin d → Fin n))
    (hM : 1 ≤ M) (hW : 1 ≤ W) (hL : S.length ≤ L)
    (x : Fin n → ℂ) (hx : ∀ i, ‖x i‖ ≤ 2 ^ s) :
    ‖(multilinearSumSLP n d e S).eval x‖ ≤ 2 ^ comboValExp n d M W L s := by
  have h1 := norm_eval_comboMultilinearSLP_le (n := n) (d := d) (M := M) (W := W) (L := L) (s := s)
    [(1, e)] S hM (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; simpa using hW)
    hL x hx
  simpa [eval_comboMultilinearSLP, eval_multilinearSumSLP] using h1

theorem evalApprox_err_of_slp_bounds {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (d M W L prec sepK : ℕ) (E : SLP f.natDegree)
    (hdeg : E.deg ≤ d * (f.natDegree + 1) + L + M + 4)
    (hdepth : E.depth ≤ M + L + d + f.natDegree + 1)
    (hconst : ∀ c, SLPGate.const c ∈ E.gates →
      ‖(c : ℂ)‖ ≤ 2 ^ max (polySize f + 1) (max 2 (bitLen (W : ℤ))))
    (hp : sepK + 3 + comboErrExp f.natDegree d M W L (polySize f) ≤ prec) :
    ‖toC (E.evalApprox prec fun i => ((labApproxP f a prec).run O).getD i (0, 0)) - slpVal ℓ E‖ ≤
      ((2 : ℝ) ^ (sepK + 3))⁻¹ := by
  have hm := hg.1
  obtain ⟨-, hc⟩ := labApprox_spec hO hg prec
  set s := polySize f
  set x : Fin f.natDegree → ℂ := fun k => (ℓ k : ℂ)
  set y : Fin f.natDegree → ℚ × ℚ := fun i => ((labApproxP f a prec).run O).getD i (0, 0)
  have hroot : ∀ k, ‖x k‖ ≤ 2 ^ s := fun k => norm_root_le hm (ℓ k).2
  have hxy : ∀ k : Fin f.natDegree, ‖toC (y k) - x k‖ ≤ ((2 : ℝ) ^ prec)⁻¹ := fun k => by
    have := (hc k).le
    rwa [zpow_neg, zpow_natCast] at this
  set cExp := max (s + 1) (max 2 (bitLen (W : ℤ)))
  set degB := d * (f.natDegree + 1) + L + M + 4
  set depthB := M + L + d + f.natDegree + 1
  set C : ℝ := 2 ^ cExp
  have hC : (2 : ℝ) ≤ C := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ cExp := pow_le_pow_right₀ (by norm_num) (by omega)
  have hC1 : (1 : ℝ) ≤ C := by linarith
  have hxC : ∀ k, ‖x k‖ ≤ C := fun k =>
    (hroot k).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hscan := SLP.scan_mag_deg x hC hxC E.gates [] [] rfl hconst (fun i => by simp)
  have hval : ∀ v ∈ E.values x, ‖v‖ ≤ C ^ degB := by
    intro v hv
    simp only [SLP.values] at hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have := hscan i
    rw [List.getD_eq_getElem _ _ hi] at this
    exact this.trans (pow_le_pow_right₀ hC1 ((getD_le_foldr_max _ _).trans hdeg))
  set B : ℝ := C ^ degB
  have hB : (1 : ℝ) ≤ B := one_le_pow₀ hC1
  have h4B : (1 : ℝ) ≤ 4 * B := by linarith
  have hB_eq : 4 * B = (2 : ℝ) ^ (2 + cExp * degB) := by
    simp only [B, C, ← pow_mul]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
  have hE_le : (4 * B) ^ E.depth * (((2 : ℝ) ^ prec)⁻¹ + (2 : ℝ) ^ (-(prec : ℤ))) ≤
      ((2 : ℝ) ^ prec)⁻¹ * (2 : ℝ) ^ comboErrExp f.natDegree d M W L s := by
    rw [zpow_neg, zpow_natCast, hB_eq]
    have hpow : ((2 : ℝ) ^ (2 + cExp * degB)) ^ E.depth ≤
        (2 : ℝ) ^ (depthB * (2 + cExp * degB)) := by
      calc ((2 : ℝ) ^ (2 + cExp * degB)) ^ E.depth
          ≤ ((2 : ℝ) ^ (2 + cExp * degB)) ^ depthB :=
            pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hdepth
        _ = (2 : ℝ) ^ (depthB * (2 + cExp * degB)) := by rw [← pow_mul, mul_comm]
    have h2inv : ((2 : ℝ) ^ prec)⁻¹ + ((2 : ℝ) ^ prec)⁻¹ = ((2 : ℝ) ^ prec)⁻¹ * 2 := by ring
    rw [h2inv]
    calc ((2 : ℝ) ^ (2 + cExp * degB)) ^ E.depth * (((2 : ℝ) ^ prec)⁻¹ * 2)
        ≤ (2 : ℝ) ^ (depthB * (2 + cExp * degB)) * (((2 : ℝ) ^ prec)⁻¹ * 2) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = ((2 : ℝ) ^ prec)⁻¹ * (2 : ℝ) ^ (depthB * (2 + cExp * degB) + 1) := by
          rw [pow_succ]; ring
      _ = ((2 : ℝ) ^ prec)⁻¹ * (2 : ℝ) ^ comboErrExp f.natDegree d M W L s := rfl
  have hgoal_le : ((2 : ℝ) ^ prec)⁻¹ * (2 : ℝ) ^ comboErrExp f.natDegree d M W L s ≤
      ((2 : ℝ) ^ (sepK + 3))⁻¹ := by
    calc ((2 : ℝ) ^ prec)⁻¹ * (2 : ℝ) ^ comboErrExp f.natDegree d M W L s
        ≤ ((2 : ℝ) ^ prec)⁻¹ * (2 : ℝ) ^ (prec - (sepK + 3)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      _ = ((2 : ℝ) ^ (sepK + 3))⁻¹ := by
          have hadd : prec = (sepK + 3) + (prec - (sepK + 3)) := by omega
          nth_rw 1 [hadd]
          rw [pow_add, mul_inv]
          field_simp
  have hsmall : (4 * B) ^ E.depth * (((2 : ℝ) ^ prec)⁻¹ + (2 : ℝ) ^ (-(prec : ℤ))) ≤ 1 :=
    (hE_le.trans hgoal_le).trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  exact (SLP.norm_evalApprox_sub_eval_le E x y prec hB (by positivity) hxy hval hsmall).trans
    (hE_le.trans hgoal_le)

theorem evalApprox_err_of_combo {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (d M W L prec sepK : ℕ) (ws : List (ℤ × (Fin d → Fin f.natDegree)))
    (S : List (Fin d → Fin f.natDegree))
    (hM : ws.length ≤ M) (hW : ∀ p ∈ ws, p.1.natAbs ≤ W) (hL : S.length ≤ L)
    (hp : sepK + 3 + comboErrExp f.natDegree d M W L (polySize f) ≤ prec) :
    ‖toC ((comboMultilinearSLP f.natDegree d ws S).evalApprox prec
        fun i => ((labApproxP f a prec).run O).getD i (0, 0)) -
      slpVal ℓ (comboMultilinearSLP f.natDegree d ws S)‖ ≤ ((2 : ℝ) ^ (sepK + 3))⁻¹ := by
  refine evalApprox_err_of_slp_bounds hO hg d M W L prec sepK _ ?_ ?_ ?_ hp
  · exact (deg_comboMultilinearSLP_le ws S).trans (by omega)
  · exact (depth_comboMultilinearSLP_le ws S).trans (by omega)
  · intro c hc
    set cExp := max (polySize f + 1) (max 2 (bitLen (W : ℤ)))
    rcases const_mem_comboMultilinearSLP ws S c hc with rfl | rfl | ⟨p, hp', rfl⟩
    · simp
    · simp; exact one_le_pow₀ (by norm_num)
    · have hb : bitLen p.1 ≤ bitLen (W : ℤ) := by
        unfold bitLen
        simpa using Nat.add_le_add_right (Nat.size_le_size (hW p hp')) 1
      exact (SLP.abs_le_two_pow_bitLen p.1).trans
        (pow_le_pow_right₀ (by norm_num) (hb.trans (le_trans (le_max_right _ _) (le_max_right _ _))))

theorem evalApprox_err_of_multilinearSum {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (d M W L prec sepK : ℕ) (e : Fin d → Fin f.natDegree)
    (S : List (Fin d → Fin f.natDegree)) (hL : S.length ≤ L)
    (hp : sepK + 3 + comboErrExp f.natDegree d M W L (polySize f) ≤ prec) :
    ‖toC ((multilinearSumSLP f.natDegree d e S).evalApprox prec
        fun i => ((labApproxP f a prec).run O).getD i (0, 0)) -
      slpVal ℓ (multilinearSumSLP f.natDegree d e S)‖ ≤ ((2 : ℝ) ^ (sepK + 3))⁻¹ := by
  refine evalApprox_err_of_slp_bounds hO hg d M W L prec sepK _ ?_ ?_ ?_ hp
  · refine (SExpr.deg_toSLP_le _).trans ?_
    unfold multilinearSumE
    have hsm := SExpr.tdeg_sumE_le (S.map (monomTupleE f.natDegree d e))
      (d * (f.natDegree + 1) + 1) fun y hy => by
        obtain ⟨u, -, rfl⟩ := List.mem_map.1 hy
        exact tdeg_monomTupleE_le e u
    rw [List.length_map] at hsm
    omega
  · exact (depth_multilinearSumSLP_le e S).trans (by omega)
  · intro c hc
    rcases const_mem_multilinearSumSLP e S c hc with rfl | rfl
    · simp
    · simp; exact one_le_pow₀ (by norm_num)

/-! ### Deterministic exponent search and greedy multilinear separator -/

/-- Exhaustive enumeration of all exponent tuples `e : Fin d → Fin n` (`n ^ d` elements). -/
def tupleExpList : (d n : ℕ) → List (Fin d → Fin n)
  | 0, _ => [Fin.elim0]
  | d + 1, n => (List.finRange n).flatMap fun i => (tupleExpList d n).map (Fin.cons i)

theorem length_tupleExpList : ∀ d n : ℕ, (tupleExpList d n).length = n ^ d
  | 0, _ => by simp [tupleExpList]
  | d + 1, n => by
    simp only [tupleExpList, List.length_flatMap]
    let lens : List ℕ := (List.finRange n).map fun (i : Fin n) =>
      ((tupleExpList d n).map fun (e : Fin d → Fin n) => (Fin.cons i e : Fin (d + 1) → Fin n)).length
    have hconst : ∀ x ∈ lens, x = n ^ d := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      rw [List.length_map, length_tupleExpList d n]
    have hsum : lens.sum = n * n ^ d := by
      have h1 := List.sum_le_length_nsmul lens (n ^ d) fun x hx => le_of_eq (hconst x hx)
      have h2 := List.length_nsmul_le_sum lens (n ^ d) fun x hx => le_of_eq (hconst x hx).symm
      have hlen : lens.length = n := by simp [lens]
      rw [hlen, smul_eq_mul] at h1 h2
      omega
    change lens.sum = n ^ (d + 1)
    rw [hsum, pow_succ']

theorem mem_tupleExpList : ∀ (d n : ℕ) (e : Fin d → Fin n), e ∈ tupleExpList d n
  | 0, _, e => by
    have : e = Fin.elim0 := Subsingleton.elim e Fin.elim0
    subst this
    simp [tupleExpList]
  | d + 1, n, e => by
    simp only [tupleExpList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
    refine ⟨e 0, Fin.tail e, mem_tupleExpList d n _, ?_⟩
    exact Fin.cons_self_tail e

/-- Binary-exponentiation helper computing `acc * sq ^ k` in `O(log (k + 1))` `qmulP` queries.

Uncharged local steps: integer division/modulo on `k` and loop control. -/
def powBinQPAux : ℕ → ℚ → ℚ → ℕ → GProg ℚ
  | 0, _, acc, _ => pure acc
  | fuel + 1, sq, acc, k =>
    if k = 0 then pure acc
    else
      (if k % 2 = 1 then qmulP acc sq else pure acc) >>= fun acc' =>
        if k / 2 = 0 then pure acc'
        else qmulP sq sq >>= fun sq' => powBinQPAux fuel sq' acc' (k / 2)

/-- Compute `q ^ K` by binary squaring in `O(log (K + 1))` `qmulP` queries.

Uncharged local steps: `powBinQPAux` loop control. -/
def powBinQP (q : ℚ) (K : ℕ) : GProg ℚ :=
  powBinQPAux (K + 1) q 1 K

theorem ratSize_pow_le (q : ℚ) : ∀ k : ℕ, ratSize (q ^ k) ≤ k * ratSize q + ratSize 1
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, Nat.add_mul, one_mul]
    have := ratSize_mul_le (q ^ k) q
    have ih := ratSize_pow_le q k
    omega

theorem run_powBinQPAux {O : GOracle} (hO : Level0Spec O) :
    ∀ (fuel : ℕ) (sq acc : ℚ) (k : ℕ), k < 2 ^ fuel →
      (powBinQPAux fuel sq acc k).run O = acc * sq ^ k
  | 0, sq, acc, k, hk => by
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simp [powBinQPAux]
  | fuel + 1, sq, acc, k, hk => by
    unfold powBinQPAux
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp only [hk0, ↓reduceIte, Prog.run_bind]
      have hdiv : k / 2 < 2 ^ fuel := by
        rw [pow_succ'] at hk; omega
      have hacc_run : (if k % 2 = 1 then qmulP acc sq else pure acc).run O =
          if k % 2 = 1 then acc * sq else acc := by
        split_ifs <;> simp [run_qmulP hO]
      rw [hacc_run]
      by_cases hdiv0 : k / 2 = 0
      · have hk1 : k = 1 := by omega
        subst hk1
        simp [hdiv0]
      · simp only [hdiv0, ↓reduceIte, Prog.run_bind, run_qmulP hO]
        rw [run_powBinQPAux hO fuel (sq * sq) _ (k / 2) hdiv]
        split_ifs with hmod
        · have hdecomp : 2 * (k / 2) + 1 = k := by omega
          calc (acc * sq) * (sq * sq) ^ (k / 2)
              = acc * (sq * (sq ^ 2) ^ (k / 2)) := by rw [← pow_two]; ring
            _ = acc * (sq * sq ^ (2 * (k / 2))) := by rw [← pow_mul]
            _ = acc * sq ^ (2 * (k / 2) + 1) := by rw [← pow_succ']
            _ = acc * sq ^ k := by rw [hdecomp]
        · have hdecomp : 2 * (k / 2) = k := by omega
          calc acc * (sq * sq) ^ (k / 2)
              = acc * (sq ^ 2) ^ (k / 2) := by rw [← pow_two]
            _ = acc * sq ^ (2 * (k / 2)) := by rw [← pow_mul]
            _ = acc * sq ^ k := by rw [hdecomp]

theorem run_powBinQP {O : GOracle} (hO : Level0Spec O) (q : ℚ) (K : ℕ) :
    (powBinQP q K).run O = q ^ K := by
  have hk : K < 2 ^ (K + 1) := lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by omega) (by omega))
  simpa [powBinQP] using run_powBinQPAux hO (K + 1) q 1 K hk

theorem queries_powBinQPAux (O : GOracle) :
    ∀ (fuel : ℕ) (sq acc : ℚ) (k : ℕ),
      (powBinQPAux fuel sq acc k).queries O ≤ 2 * (Nat.log 2 k + 1)
  | 0, _, _, _ => by simp [powBinQPAux]
  | fuel + 1, sq, acc, k => by
    unfold powBinQPAux
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte, Prog.queries_bind]
      have q1 : (if k % 2 = 1 then qmulP acc sq else pure acc).queries O ≤ 1 := by
        split_ifs <;> simp [queries_qmulP]
      by_cases hdiv : k / 2 = 0
      · simp only [hdiv, ↓reduceIte]
        change (if k % 2 = 1 then qmulP acc sq else pure acc).queries O + 0 ≤ _
        omega
      · simp only [hdiv, ↓reduceIte, Prog.queries_bind, queries_qmulP]
        have hk2 : 2 ≤ k := by omega
        have hlog : Nat.log 2 (k / 2) = Nat.log 2 k - 1 := Nat.log_div_base 2 k
        have hpos : 0 < Nat.log 2 k := Nat.log_pos (by omega) hk2
        have ih := queries_powBinQPAux O fuel ((qmulP sq sq).run O)
          ((if k % 2 = 1 then qmulP acc sq else pure acc).run O) (k / 2)
        omega

theorem allQ_powBinQPAux {O : GOracle} (hO : Level0Spec O) (q : ℚ) (K : ℕ) :
    ∀ (fuel a m k : ℕ), a + m * k ≤ K →
      (powBinQPAux fuel (q ^ m) (q ^ a) k).AllQ O fun r =>
        r.size ≤ K * ratSize q + 2 * ratSize 1
  | 0, _, _, _, _ => trivial
  | fuel + 1, a, m, k, hle => by
    unfold powBinQPAux
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte, allQ_bind]
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hmk_le : m ≤ m * k := Nat.le_mul_of_pos_right m hk1
      have hacc_run : (if k % 2 = 1 then qmulP (q ^ a) (q ^ m) else pure (q ^ a)).run O =
          q ^ (a + if k % 2 = 1 then m else 0) := by
        split_ifs with hmod
        · simp [run_qmulP hO, pow_add]
        · simp
      refine ⟨?_, ?_⟩
      · split_ifs with hmod
        · rw [allQ_qmulP]
          simp only [Query.size, PrimOp.size]
          have h1 := ratSize_pow_le q a
          have h2 := ratSize_pow_le q m
          have hsum : a + m ≤ K := by omega
          have hmul : (a + m) * ratSize q ≤ K * ratSize q := Nat.mul_le_mul_right _ hsum
          nlinarith
        · trivial
      · rw [hacc_run]
        by_cases hdiv : k / 2 = 0
        · simp [hdiv]
        · simp only [hdiv, ↓reduceIte, allQ_bind, allQ_qmulP, run_qmulP hO]
          have hk2 : 2 ≤ k := by omega
          have h2m : 2 * m ≤ m * k := by nlinarith
          refine ⟨?_, ?_⟩
          · simp only [Query.size, PrimOp.size]
            have h1 := ratSize_pow_le q m
            have hmul : (m + m) * ratSize q ≤ K * ratSize q := Nat.mul_le_mul_right _ (by omega)
            nlinarith
          · have hsq_eq : q ^ m * q ^ m = q ^ (2 * m) := by rw [two_mul, pow_add]
            rw [hsq_eq]
            refine allQ_powBinQPAux hO q K fuel (a + if k % 2 = 1 then m else 0) (2 * m) (k / 2) ?_
            split_ifs with hmod
            · have : 2 * (k / 2) + 1 = k := by omega
              nlinarith
            · have : 2 * (k / 2) = k := by omega
              nlinarith

theorem cost_powBinQP {O : GOracle} {K₀ : ℕ} (hO : Level0Spec O)
    (hK₀ : ∀ q : Query, O.cost q ≤ K₀ * (q.size + 2) ^ K₀) (q : ℚ) (K : ℕ) :
    (powBinQP q K).cost O ≤
      2 * (Nat.log 2 K + 1) * (K₀ * (K * ratSize q + 2 * ratSize 1 + 2) ^ K₀) := by
  have hall : (powBinQPAux (K + 1) q 1 K).AllQ O fun r => r.size ≤ K * ratSize q + 2 * ratSize 1 := by
    simpa only [pow_one, pow_zero] using allQ_powBinQPAux hO q K (K + 1) 0 1 K (by omega)
  have h1 := cost_le_of_allQ_size O hK₀ _ hall
  have h2 := queries_powBinQPAux O (K + 1) q 1 K
  exact h1.trans (Nat.mul_le_mul_right _ h2)

/-- Exact computable test `(1 / 2 : ℚ) ^ E < d` without materializing `2 ^ E`. -/
def gtTwoNegPow (d : ℚ) (E : ℕ) : Bool :=
  if d ≤ 0 then false
  else
    let bn := Nat.size d.num.natAbs
    let bm := Nat.size d.den
    if bm + 1 ≤ bn + E then true
    else if bn + E + 1 ≤ bm then false
    else decide (d.den >>> E < d.num.natAbs)

theorem gtTwoNegPow_iff (d : ℚ) (E : ℕ) : gtTwoNegPow d E = true ↔ (1 / 2 : ℚ) ^ E < d := by
  unfold gtTwoNegPow
  by_cases hd : d ≤ 0
  · simp only [hd, ↓reduceIte, Bool.false_eq_true, false_iff, not_lt]
    exact hd.trans (by positivity)
  · simp only [hd, ↓reduceIte]
    have hdpos : 0 < d := lt_of_not_ge hd
    have hnum_pos : 0 < d.num := by
      have hq : (0 : ℚ) < (d.num : ℚ) := by
        have hmul : (d.num : ℚ) = d * (d.den : ℚ) := by
          rw [Rat.mul_den_eq_num]
        rw [hmul]
        exact mul_pos hdpos (by exact_mod_cast d.den_pos)
      exact_mod_cast hq
    have hna_pos : 0 < d.num.natAbs := Int.natAbs_pos.2 hnum_pos.ne'
    have hna_eq : (d.num.natAbs : ℤ) = d.num := Int.ofNat_natAbs_of_nonneg hnum_pos.le
    have hiff : (1 / 2 : ℚ) ^ E < d ↔ d.den < d.num.natAbs * 2 ^ E := by
      have hlhs : (1 / 2 : ℚ) ^ E = (1 : ℚ) / ((2 ^ E : ℕ) : ℚ) := by
        rw [one_div, inv_pow]; push_cast; rw [one_div]
      have hrhs : d = ((d.num.natAbs : ℕ) : ℚ) / (d.den : ℚ) := by
        have h := (Rat.num_div_den d).symm
        rwa [← hna_eq, Int.cast_natCast] at h
      conv_lhs => rw [hlhs, hrhs]
      rw [div_lt_div_iff₀ (by positivity) (by exact_mod_cast d.den_pos)]
      norm_cast
      rw [one_mul]
    rw [hiff]
    set bn := Nat.size d.num.natAbs
    set bm := Nat.size d.den
    have hbn_pos : 1 ≤ bn := by
      by_contra h
      have h0 : bn = 0 := by omega
      have hlt := Nat.lt_size_self d.num.natAbs
      change d.num.natAbs < 2 ^ bn at hlt
      rw [h0, pow_zero] at hlt
      omega
    have hbm_pos : 1 ≤ bm := by
      by_contra h
      have h0 : bm = 0 := by omega
      have hlt := Nat.lt_size_self d.den
      change d.den < 2 ^ bm at hlt
      rw [h0, pow_zero] at hlt
      have := d.den_pos
      omega
    have hbn_lo : 2 ^ (bn - 1) ≤ d.num.natAbs := by
      by_contra h
      rw [not_le] at h
      have hs := Nat.size_le.2 h
      change bn ≤ bn - 1 at hs
      omega
    have hbn_hi : d.num.natAbs < 2 ^ bn := Nat.lt_size_self d.num.natAbs
    have hbm_lo : 2 ^ (bm - 1) ≤ d.den := by
      by_contra h
      rw [not_le] at h
      have hs := Nat.size_le.2 h
      change bm ≤ bm - 1 at hs
      omega
    have hbm_hi : d.den < 2 ^ bm := Nat.lt_size_self d.den
    split_ifs with h1 h2
    · simp only [true_iff]
      calc d.den < 2 ^ bm := hbm_hi
        _ ≤ 2 ^ (bn - 1 + E) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2 ^ (bn - 1) * 2 ^ E := pow_add 2 (bn - 1) E
        _ ≤ d.num.natAbs * 2 ^ E := Nat.mul_le_mul_right _ hbn_lo
    · simp only [false_iff, not_lt]
      calc d.num.natAbs * 2 ^ E ≤ 2 ^ bn * 2 ^ E := Nat.mul_le_mul_right _ hbn_hi.le
        _ = 2 ^ (bn + E) := (pow_add 2 bn E).symm
        _ ≤ 2 ^ (bm - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ d.den := hbm_lo
    · simp only [decide_eq_true_eq, Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_iff_lt_mul (by positivity)

/-- Computable pair-separation check at given precision `prec` and separation threshold `sepK`,
using precomputed root approximations `c`.

Uncharged local steps: `E₁.evalApprox` and `E₂.evalApprox` (`O((E₁.size + E₂.size) · prec)`
rational arithmetic, charged via `stepsLinP (E₁.size + E₂.size + 1)`), plus `gtTwoNegPow` (`O(1)`
size check or bit-shift bounded by `Nat.size d.den`) and those of `distSqP` / `qleP`. -/
def checkPairSepP {n : ℕ} (prec sepK : ℕ) (c : List (ℚ × ℚ)) (E₁ E₂ : SLP n) : GProg Bool := do
  let v₁ := E₁.evalApprox prec fun i => c.getD i (0, 0)
  let v₂ := E₂.evalApprox prec fun i => c.getD i (0, 0)
  stepsLinP (E₁.size + E₂.size + 1)
  let d ← distSqP v₁ v₂
  let b0 ← qleP d 0
  if b0 then pure false
  else pure (gtTwoNegPow d (2 * (sepK + 1)))

theorem run_checkPairSepP {O : GOracle} (hO : Level0Spec O) {n : ℕ}
    (prec sepK : ℕ) (c : List (ℚ × ℚ)) (E₁ E₂ : SLP n) :
    (checkPairSepP prec sepK c E₁ E₂).run O = true ↔
      (1 / 4 : ℚ) ^ (sepK + 1) <
        distSq (E₁.evalApprox prec fun i => c.getD i (0, 0))
          (E₂.evalApprox prec fun i => c.getD i (0, 0)) := by
  have hpow : (1 / 4 : ℚ) ^ (sepK + 1) = (1 / 2 : ℚ) ^ (2 * (sepK + 1)) := by
    rw [show (1 / 4 : ℚ) = (1 / 2 : ℚ) ^ 2 by norm_num, ← pow_mul]
  simp only [checkPairSepP, Prog.run_bind, run_distSqP hO, run_qleP hO]
  by_cases hle :
      distSq (E₁.evalApprox prec fun i => c.getD i (0, 0))
        (E₂.evalApprox prec fun i => c.getD i (0, 0)) ≤ 0
  · have hdec : decide (distSq (E₁.evalApprox prec fun i => c.getD i (0, 0))
        (E₂.evalApprox prec fun i => c.getD i (0, 0)) ≤ 0) = true := decide_eq_true hle
    simp only [hdec, ↓reduceIte, Prog.run_pure', Bool.false_eq_true, false_iff, not_lt]
    exact hle.trans (by positivity)
  · have hdec : decide (distSq (E₁.evalApprox prec fun i => c.getD i (0, 0))
        (E₂.evalApprox prec fun i => c.getD i (0, 0)) ≤ 0) = false := decide_eq_false hle
    simp only [hdec, Bool.false_eq_true, ↓reduceIte, Prog.run_pure', gtTwoNegPow_iff, hpow]

/-- Search `tupleExpList d n` deterministically for an exponent tuple separating `S₁` and `S₂`.

Uncharged local steps: building `multilinearSumSLP` (`O(|S₁| + |S₂|)` tree nodes per candidate)
and those of `checkPairSepP`. -/
def findSepExpFromApproxP (n d prec sepK : ℕ) (c : List (ℚ × ℚ))
    (S₁ S₂ : List (Fin d → Fin n)) : GProg (Option (Fin d → Fin n)) :=
  (tupleExpList d n).foldlM (fun acc e =>
    match acc with
    | some _ => pure acc
    | none => do
      let ok ← checkPairSepP prec sepK c
        (multilinearSumSLP n d e S₁) (multilinearSumSLP n d e S₂)
      pure (if ok = true then some e else none)) none

/-- Check whether `ws` separates every pair in `targets` simultaneously at `(prec, sepK)`.

Uncharged local steps: building `comboMultilinearSLP` and those of `checkPairSepP`. -/
def checkWeightAllP (n d prec sepK : ℕ) (c : List (ℚ × ℚ))
    (targets : List (List (Fin d → Fin n) × List (Fin d → Fin n)))
    (ws : List (ℤ × (Fin d → Fin n))) : GProg Bool :=
  targets.foldlM (fun acc p =>
    if acc = true then
      checkPairSepP prec sepK c
        (comboMultilinearSLP n d ws p.1) (comboMultilinearSLP n d ws p.2)
    else pure false) true

/-- Search `lam ∈ {0, 1, …, targets.length}` for a greedy weight `lam` preserving all separations
in `targets` when appending `(lam, e)` to `ws`.

Uncharged local steps: those of `checkWeightAllP`. -/
def findGreedyWeightFromApproxP (n d prec sepK : ℕ) (c : List (ℚ × ℚ))
    (targets : List (List (Fin d → Fin n) × List (Fin d → Fin n)))
    (ws : List (ℤ × (Fin d → Fin n))) (e : Fin d → Fin n) : GProg (Option ℤ) :=
  ((List.range (targets.length + 1)).map Int.ofNat).foldlM (fun acc lam =>
    match acc with
    | some _ => pure acc
    | none => do
      let ok ← checkWeightAllP n d prec sepK c targets (ws ++ [(lam, e)])
      pure (if ok = true then some lam else none)) none

/-- Single greedy separation step for `multilinearSepFromApproxP`.

Uncharged local steps: list concatenation and those of `findSepExpFromApproxP` and
`findGreedyWeightFromApproxP`. -/
def multilinearSepStepP (n d prec sepK : ℕ) (c : List (ℚ × ℚ))
    (acc : Option (List (List (Fin d → Fin n) × List (Fin d → Fin n)) ×
      List (ℤ × (Fin d → Fin n))))
    (p : List (Fin d → Fin n) × List (Fin d → Fin n)) :
    GProg (Option (List (List (Fin d → Fin n) × List (Fin d → Fin n)) ×
      List (ℤ × (Fin d → Fin n)))) :=
  match acc with
  | none => pure none
  | some (done, ws) => do
    let me ← findSepExpFromApproxP n d prec sepK c p.1 p.2
    match me with
    | none => pure none
    | some e => do
      let targets := done ++ [p]
      let mlam ← findGreedyWeightFromApproxP n d prec sepK c targets ws e
      match mlam with
      | none => pure none
      | some lam => pure (some (targets, ws ++ [(lam, e)]))

/-- Given precomputed root approximations `c`, greedily construct `ws : List (ℤ × (Fin d → Fin n))`
such that `comboMultilinearSLP n d ws` separates every pair `(S₁, S₂) ∈ pairs`.

Uncharged local steps: those of `multilinearSepStepP`. -/
def multilinearSepFromApproxP (n d prec sepK : ℕ) (c : List (ℚ × ℚ))
    (pairs : List (List (Fin d → Fin n) × List (Fin d → Fin n))) :
    GProg (Option (List (ℤ × (Fin d → Fin n)))) := do
  let st ← pairs.foldlM (multilinearSepStepP n d prec sepK c) (some ([], []))
  pure (st.map Prod.snd)

/-- Deterministic multilinear separation SLP builder with explicit precision `(prec, sepK)`.

Uncharged local steps: those of `labApproxP` and `multilinearSepFromApproxP`. -/
def multilinearSepWithPrecP (f : ℤ[X]) (a : List (ℚ × ℚ)) (d prec sepK : ℕ)
    (pairs : List (List (Fin d → Fin f.natDegree) × List (Fin d → Fin f.natDegree))) :
    GProg (Option (List (ℤ × (Fin d → Fin f.natDegree)))) := do
  let c ← labApproxP f a prec
  multilinearSepFromApproxP f.natDegree d prec sepK c pairs

/-- Maximum list length among pairs. -/
def maxPairLen {α : Type*} (pairs : List (List α × List α)) : ℕ :=
  pairs.foldl (fun m p => max m (max p.1.length p.2.length)) 0

/-- Deterministic multilinear separation SLP builder using the Liouville/stable-separation
precision bound (`Gal`-invariant sets are guaranteed to succeed).

Uncharged local steps: computing `comboValExp`, `comboErrExp`, and `sepK`/`prec` arithmetic,
plus those of `multilinearSepWithPrecP`. -/
def multilinearSepP (f : ℤ[X]) (a : List (ℚ × ℚ)) (d : ℕ)
    (pairs : List (List (Fin d → Fin f.natDegree) × List (Fin d → Fin f.natDegree))) :
    GProg (Option (List (ℤ × (Fin d → Fin f.natDegree)))) :=
  let M := max 1 pairs.length
  let L := maxPairLen pairs
  let V := comboValExp f.natDegree d M M L (polySize f)
  let sepK := (V + 2) * 4
  let prec := sepK + 3 + comboErrExp f.natDegree d M M L (polySize f)
  multilinearSepWithPrecP f a d prec sepK pairs

/-- Deterministic multilinear separation SLP builder for an `M`-element `Gal`-permuted family
of tuple sets (using the Liouville separation exponent `M * M`).

Uncharged local steps: computing `comboValExp`, `comboErrExp`, and `sepK`/`prec` arithmetic,
plus those of `multilinearSepWithPrecP`. -/
def multilinearSepFamilyP (f : ℤ[X]) (a : List (ℚ × ℚ)) (d M : ℕ)
    (pairs : List (List (Fin d → Fin f.natDegree) × List (Fin d → Fin f.natDegree))) :
    GProg (Option (List (ℤ × (Fin d → Fin f.natDegree)))) :=
  let Mc := max 1 pairs.length
  let L := maxPairLen pairs
  let V := comboValExp f.natDegree d Mc Mc L (polySize f)
  let sepK := (V + 1) * (M * M)
  let prec := sepK + 3 + comboErrExp f.natDegree d Mc Mc L (polySize f)
  multilinearSepWithPrecP f a d prec sepK pairs

theorem maxPairLen_spec {α : Type*} (pairs : List (List α × List α)) :
    ∀ p ∈ pairs, p.1.length ≤ maxPairLen pairs ∧ p.2.length ≤ maxPairLen pairs := by
  have hgen : ∀ (l : List (List α × List α)) (m₀ : ℕ),
      m₀ ≤ l.foldl (fun m p => max m (max p.1.length p.2.length)) m₀ ∧
      ∀ p ∈ l, p.1.length ≤ l.foldl (fun m p => max m (max p.1.length p.2.length)) m₀ ∧
        p.2.length ≤ l.foldl (fun m p => max m (max p.1.length p.2.length)) m₀ := by
    intro l
    induction l with
    | nil => intro m₀; simp
    | cons x l ih =>
      intro m₀
      rw [List.foldl_cons]
      obtain ⟨hge, hmem⟩ := ih (max m₀ (max x.1.length x.2.length))
      refine ⟨(le_max_left _ _).trans hge, fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨(le_max_left _ _ |>.trans (le_max_right _ _)).trans hge,
          (le_max_right _ _ |>.trans (le_max_right _ _)).trans hge⟩
      · exact hmem p hp
  exact (hgen pairs 0).2

theorem evalApprox_err_of_prec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (E : SLP f.natDegree) (prec sepK : ℕ)
    (hp : sepK + 3 + slpΔ E * (polySize f + 4) ≤ prec) :
    ‖toC (E.evalApprox prec fun i => ((labApproxP f a prec).run O).getD i (0, 0)) - slpVal ℓ E‖ ≤
      ((2 : ℝ) ^ (sepK + 3))⁻¹ := by
  have hm := hg.1
  obtain ⟨-, hc⟩ := labApprox_spec hO hg prec
  have hroot : ∀ k, ‖(ℓ k : ℂ)‖ ≤ 2 ^ polySize f := fun k => norm_root_le hm (ℓ k).2
  have hxy : ∀ k : Fin f.natDegree,
      ‖toC (((labApproxP f a prec).run O).getD k (0, 0)) - (ℓ k : ℂ)‖ ≤ ((2 : ℝ) ^ prec)⁻¹ :=
    fun k => by
      have := (hc k).le
      rwa [zpow_neg, zpow_natCast] at this
  have hps : slpΔ E * (polySize f + 4) ≤ prec := by omega
  refine (slp_err E (fun k => (ℓ k : ℂ)) _ hroot hxy hps).trans ?_
  calc ((2 : ℝ) ^ prec)⁻¹ * 2 ^ (slpΔ E * (polySize f + 4))
      ≤ ((2 : ℝ) ^ prec)⁻¹ * 2 ^ (prec - (sepK + 3)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    _ = ((2 : ℝ) ^ (sepK + 3))⁻¹ := by
        have hadd : prec = (sepK + 3) + (prec - (sepK + 3)) := by omega
        nth_rw 1 [hadd]
        rw [pow_add, mul_inv]
        field_simp

theorem checkPairSepP_sound {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (prec sepK : ℕ) (E₁ E₂ : SLP f.natDegree)
    (he₁ : ‖toC (E₁.evalApprox prec fun i => ((labApproxP f a prec).run O).getD i (0, 0)) -
      slpVal ℓ E₁‖ ≤ ((2 : ℝ) ^ (sepK + 3))⁻¹)
    (he₂ : ‖toC (E₂.evalApprox prec fun i => ((labApproxP f a prec).run O).getD i (0, 0)) -
      slpVal ℓ E₂‖ ≤ ((2 : ℝ) ^ (sepK + 3))⁻¹)
    (hok : (checkPairSepP prec sepK ((labApproxP f a prec).run O) E₁ E₂).run O = true) :
    slpVal ℓ E₁ ≠ slpVal ℓ E₂ := by
  rw [run_checkPairSepP hO] at hok
  set c := (labApproxP f a prec).run O
  set v₁ := E₁.evalApprox prec fun i => c.getD i (0, 0)
  set v₂ := E₂.evalApprox prec fun i => c.getD i (0, 0)
  set u : ℝ := ((2 : ℝ) ^ sepK)⁻¹
  have hu : 0 < u := by positivity
  have hθ : ((((1 / 4 : ℚ) ^ (sepK + 1)) : ℚ) : ℝ) = (u / 2) ^ 2 := by
    rw [quarter_pow_cast']
    congr 1
    simp only [u, pow_succ, mul_inv]
    ring
  rw [← Rat.cast_lt (K := ℝ), distSq_cast, hθ] at hok
  have e₁ : ‖toC v₁ - slpVal ℓ E₁‖ ≤ u / 8 := by
    refine he₁.trans (le_of_eq ?_)
    simp only [u, pow_add, mul_inv]; norm_num; ring
  have e₂ : ‖toC v₂ - slpVal ℓ E₂‖ ≤ u / 8 := by
    refine he₂.trans (le_of_eq ?_)
    simp only [u, pow_add, mul_inv]; norm_num; ring
  intro heq
  have hle : ‖toC v₁ - toC v₂‖ ≤ u / 4 := by
    have := norm_sub_le_norm_sub_add_norm_sub (toC v₁) (slpVal ℓ E₂) (toC v₂)
    rw [norm_sub_rev (slpVal ℓ E₂)] at this
    rw [heq] at e₁
    linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  nlinarith

theorem checkPairSepP_complete {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (prec sepK : ℕ) (E₁ E₂ : SLP f.natDegree)
    (he₁ : ‖toC (E₁.evalApprox prec fun i => ((labApproxP f a prec).run O).getD i (0, 0)) -
      slpVal ℓ E₁‖ ≤ ((2 : ℝ) ^ (sepK + 3))⁻¹)
    (he₂ : ‖toC (E₂.evalApprox prec fun i => ((labApproxP f a prec).run O).getD i (0, 0)) -
      slpVal ℓ E₂‖ ≤ ((2 : ℝ) ^ (sepK + 3))⁻¹)
    (hsep : ((2 : ℝ) ^ sepK)⁻¹ ≤ ‖slpVal ℓ E₁ - slpVal ℓ E₂‖) :
    (checkPairSepP prec sepK ((labApproxP f a prec).run O) E₁ E₂).run O = true := by
  rw [run_checkPairSepP hO]
  set c := (labApproxP f a prec).run O
  set v₁ := E₁.evalApprox prec fun i => c.getD i (0, 0)
  set v₂ := E₂.evalApprox prec fun i => c.getD i (0, 0)
  set u : ℝ := ((2 : ℝ) ^ sepK)⁻¹
  have hu : 0 < u := by positivity
  have e₁ : ‖toC v₁ - slpVal ℓ E₁‖ ≤ u / 8 := by
    refine he₁.trans (le_of_eq ?_)
    simp only [u, pow_add, mul_inv]; norm_num; ring
  have e₂ : ‖toC v₂ - slpVal ℓ E₂‖ ≤ u / 8 := by
    refine he₂.trans (le_of_eq ?_)
    simp only [u, pow_add, mul_inv]; norm_num; ring
  have tri : ‖slpVal ℓ E₁ - slpVal ℓ E₂‖ ≤
      ‖slpVal ℓ E₁ - toC v₁‖ + ‖toC v₁ - toC v₂‖ + ‖toC v₂ - slpVal ℓ E₂‖ := by
    calc _ = ‖(slpVal ℓ E₁ - toC v₁) + (toC v₁ - toC v₂) + (toC v₂ - slpVal ℓ E₂)‖ := by
          congr 1; ring
      _ ≤ _ := norm_add₃_le
  rw [norm_sub_rev (slpVal ℓ E₁) (toC v₁)] at tri
  have h3 : 3 * u / 4 ≤ ‖toC v₁ - toC v₂‖ := by change u ≤ _ at hsep; linarith
  have hθ : ((((1 / 4 : ℚ) ^ (sepK + 1)) : ℚ) : ℝ) = (u / 2) ^ 2 := by
    rw [quarter_pow_cast']
    congr 1
    simp only [u, pow_succ, mul_inv]
    ring
  rw [← Rat.cast_lt (K := ℝ), distSq_cast, hθ]
  have h5 := pow_le_pow_left₀ (by positivity) h3 2
  nlinarith

theorem findSepExpFromApproxP_sound {O : GOracle} (n d prec sepK : ℕ) (c : List (ℚ × ℚ))
    (S₁ S₂ : List (Fin d → Fin n)) (e : Fin d → Fin n)
    (he : (findSepExpFromApproxP n d prec sepK c S₁ S₂).run O = some e) :
    (checkPairSepP prec sepK c (multilinearSumSLP n d e S₁) (multilinearSumSLP n d e S₂)).run O =
      true := by
  unfold findSepExpFromApproxP at he
  rw [run_foldlM] at he
  have hinv : ∀ (l : List (Fin d → Fin n)) (acc : Option (Fin d → Fin n)),
      (∀ e₀, acc = some e₀ →
        (checkPairSepP prec sepK c (multilinearSumSLP n d e₀ S₁)
          (multilinearSumSLP n d e₀ S₂)).run O = true) →
      ∀ e₀, (l.foldl (fun acc e => (match acc with
        | some _ => pure acc
        | none => do
          let ok ← checkPairSepP prec sepK c
            (multilinearSumSLP n d e S₁) (multilinearSumSLP n d e S₂)
          pure (if ok = true then some e else none)).run O) acc) = some e₀ →
        (checkPairSepP prec sepK c (multilinearSumSLP n d e₀ S₁)
          (multilinearSumSLP n d e₀ S₂)).run O = true := by
    intro l
    induction l with
    | nil => intro acc hacc e₀ he₀; exact hacc e₀ he₀
    | cons x l ih =>
      intro acc hacc e₀ he₀
      rw [List.foldl_cons] at he₀
      refine ih _ ?_ e₀ he₀
      intro e₁ he₁
      cases acc with
      | some a => exact hacc e₁ he₁
      | none =>
        simp only [Prog.run_bind, Prog.run_pure'] at he₁
        split_ifs at he₁ with hok
        · injection he₁ with ha; subst ha; exact hok
  exact hinv (tupleExpList d n) none (fun _ h => by cases h) e he

theorem findSepExpFromApproxP_complete {O : GOracle} (n d prec sepK : ℕ) (c : List (ℚ × ℚ))
    (S₁ S₂ : List (Fin d → Fin n))
    (hex : ∃ e : Fin d → Fin n,
      (checkPairSepP prec sepK c (multilinearSumSLP n d e S₁)
        (multilinearSumSLP n d e S₂)).run O = true) :
    ((findSepExpFromApproxP n d prec sepK c S₁ S₂).run O).isSome = true := by
  obtain ⟨e₀, he₀⟩ := hex
  have hmem := mem_tupleExpList d n e₀
  unfold findSepExpFromApproxP
  rw [run_foldlM]
  have hinv : ∀ (l : List (Fin d → Fin n)) (acc : Option (Fin d → Fin n)),
      (acc.isSome = true ∨ ∃ e ∈ l,
        (checkPairSepP prec sepK c (multilinearSumSLP n d e S₁)
          (multilinearSumSLP n d e S₂)).run O = true) →
      (l.foldl (fun acc e => (match acc with
        | some _ => pure acc
        | none => do
          let ok ← checkPairSepP prec sepK c
            (multilinearSumSLP n d e S₁) (multilinearSumSLP n d e S₂)
          pure (if ok = true then some e else none)).run O) acc).isSome = true := by
    intro l
    induction l with
    | nil =>
      intro acc h
      rcases h with h | ⟨e, he, _⟩
      · exact h
      · cases he
    | cons x l ih =>
      intro acc h
      rw [List.foldl_cons]
      refine ih _ ?_
      cases acc with
      | some a => exact Or.inl rfl
      | none =>
        simp only [Prog.run_bind, Prog.run_pure']
        rcases h with h | ⟨e, he, hok⟩
        · cases h
        · rcases List.mem_cons.1 he with rfl | he
          · simp [hok]
          · split_ifs
            · exact Or.inl rfl
            · exact Or.inr ⟨e, he, hok⟩
  exact hinv (tupleExpList d n) none (Or.inr ⟨e₀, hmem, he₀⟩)

theorem checkWeightAllP_iff {O : GOracle} (n d prec sepK : ℕ) (c : List (ℚ × ℚ))
    (targets : List (List (Fin d → Fin n) × List (Fin d → Fin n)))
    (ws : List (ℤ × (Fin d → Fin n))) :
    (checkWeightAllP n d prec sepK c targets ws).run O = true ↔
      ∀ p ∈ targets,
        (checkPairSepP prec sepK c (comboMultilinearSLP n d ws p.1)
          (comboMultilinearSLP n d ws p.2)).run O = true := by
  unfold checkWeightAllP
  rw [run_foldlM]
  have hinv : ∀ (l : List (List (Fin d → Fin n) × List (Fin d → Fin n))) (acc : Bool),
      (l.foldl (fun acc p => (if acc = true then
        checkPairSepP prec sepK c (comboMultilinearSLP n d ws p.1) (comboMultilinearSLP n d ws p.2)
        else pure false).run O) acc) = true ↔
      acc = true ∧ ∀ p ∈ l, (checkPairSepP prec sepK c
        (comboMultilinearSLP n d ws p.1) (comboMultilinearSLP n d ws p.2)).run O = true := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons p l ih =>
      intro acc
      rw [List.foldl_cons, ih]
      cases acc
      · simp
      · simp only [↓reduceIte, true_and, List.mem_cons, forall_eq_or_imp]
  simpa using hinv targets true

theorem findGreedyWeightFromApproxP_sound {O : GOracle} (n d prec sepK : ℕ) (c : List (ℚ × ℚ))
    (targets : List (List (Fin d → Fin n) × List (Fin d → Fin n)))
    (ws : List (ℤ × (Fin d → Fin n))) (e : Fin d → Fin n) (lam : ℤ)
    (hlam : (findGreedyWeightFromApproxP n d prec sepK c targets ws e).run O = some lam) :
    lam ∈ (List.range (targets.length + 1)).map Int.ofNat ∧
    ∀ p ∈ targets, (checkPairSepP prec sepK c
      (comboMultilinearSLP n d (ws ++ [(lam, e)]) p.1)
      (comboMultilinearSLP n d (ws ++ [(lam, e)]) p.2)).run O = true := by
  unfold findGreedyWeightFromApproxP at hlam
  rw [run_foldlM] at hlam
  have hinv : ∀ (l : List ℤ) (acc : Option ℤ),
      (∀ lam₀, acc = some lam₀ →
        lam₀ ∈ (List.range (targets.length + 1)).map Int.ofNat ∧
        (checkWeightAllP n d prec sepK c targets (ws ++ [(lam₀, e)])).run O = true) →
      (∀ x ∈ l, x ∈ (List.range (targets.length + 1)).map Int.ofNat) →
      ∀ lam₀, l.foldl (fun acc lam => (match acc with
        | some _ => pure acc
        | none => do
          let ok ← checkWeightAllP n d prec sepK c targets (ws ++ [(lam, e)])
          pure (if ok = true then some lam else none)).run O) acc = some lam₀ →
        lam₀ ∈ (List.range (targets.length + 1)).map Int.ofNat ∧
        (checkWeightAllP n d prec sepK c targets (ws ++ [(lam₀, e)])).run O = true := by
    intro l
    induction l with
    | nil => intro acc hacc _ lam₀ h; exact hacc lam₀ h
    | cons x l ih =>
      intro acc hacc hl lam₀ h
      rw [List.foldl_cons] at h
      refine ih _ ?_ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) lam₀ h
      intro lam₁ h1
      cases acc with
      | some a => exact hacc lam₁ h1
      | none =>
        simp only [Prog.run_bind, Prog.run_pure'] at h1
        split_ifs at h1 with hok
        · injection h1 with ha; subst ha
          exact ⟨hl x List.mem_cons_self, hok⟩
  obtain ⟨hm, hchk⟩ := hinv _ none (fun _ h => by cases h) (fun x hx => hx) lam hlam
  exact ⟨hm, (checkWeightAllP_iff n d prec sepK c targets (ws ++ [(lam, e)])).1 hchk⟩

theorem findGreedyWeightFromApproxP_complete {O : GOracle} (n d prec sepK : ℕ) (c : List (ℚ × ℚ))
    (targets : List (List (Fin d → Fin n) × List (Fin d → Fin n)))
    (ws : List (ℤ × (Fin d → Fin n))) (e : Fin d → Fin n)
    (hex : ∃ lam ∈ (List.range (targets.length + 1)).map Int.ofNat,
      (checkWeightAllP n d prec sepK c targets (ws ++ [(lam, e)])).run O = true) :
    ((findGreedyWeightFromApproxP n d prec sepK c targets ws e).run O).isSome = true := by
  obtain ⟨lam₀, hmem, hok₀⟩ := hex
  unfold findGreedyWeightFromApproxP
  rw [run_foldlM]
  have hinv : ∀ (l : List ℤ) (acc : Option ℤ),
      (acc.isSome = true ∨ ∃ lam ∈ l,
        (checkWeightAllP n d prec sepK c targets (ws ++ [(lam, e)])).run O = true) →
      (l.foldl (fun acc lam => (match acc with
        | some _ => pure acc
        | none => do
          let ok ← checkWeightAllP n d prec sepK c targets (ws ++ [(lam, e)])
          pure (if ok = true then some lam else none)).run O) acc).isSome = true := by
    intro l
    induction l with
    | nil =>
      intro acc h
      rcases h with h | ⟨_, he, _⟩
      · exact h
      · cases he
    | cons x l ih =>
      intro acc h
      rw [List.foldl_cons]
      refine ih _ ?_
      cases acc with
      | some a => exact Or.inl rfl
      | none =>
        simp only [Prog.run_bind, Prog.run_pure']
        rcases h with h | ⟨lam, he, hok⟩
        · cases h
        · rcases List.mem_cons.1 he with rfl | he
          · simp [hok]
          · split_ifs
            · exact Or.inl rfl
            · exact Or.inr ⟨lam, he, hok⟩
  exact hinv _ none (Or.inr ⟨lam₀, hmem, hok₀⟩)

theorem multilinearSepFromApproxP_spec {O : GOracle} (n d prec sepK : ℕ) (c : List (ℚ × ℚ))
    (pairs : List (List (Fin d → Fin n) × List (Fin d → Fin n))) (ws : List (ℤ × (Fin d → Fin n)))
    (hws : (multilinearSepFromApproxP n d prec sepK c pairs).run O = some ws) :
    ws.length = pairs.length ∧
    (∀ q ∈ ws, q.1.natAbs ≤ pairs.length) ∧
    ∀ p ∈ pairs, (checkPairSepP prec sepK c
      (comboMultilinearSLP n d ws p.1) (comboMultilinearSLP n d ws p.2)).run O = true := by
  unfold multilinearSepFromApproxP at hws
  simp only [Prog.run_bind, Prog.run_pure', run_foldlM] at hws
  let stepFn := fun acc p => (multilinearSepStepP n d prec sepK c acc p).run O
  have hnil : ∀ (l' : List (List (Fin d → Fin n) × List (Fin d → Fin n))) d₁ w₁,
      l'.foldl stepFn none = some (d₁, w₁) → False := by
    intro l'
    induction l' with
    | nil => intro d₁ w₁ hf; cases hf
    | cons z l' ihl =>
      intro d₁ w₁ hf
      rw [List.foldl_cons] at hf
      have hnone : stepFn none z = none := by simp [stepFn, multilinearSepStepP]
      rw [hnone] at hf
      exact ihl d₁ w₁ hf
  have hmono : ∀ (l' : List (List (Fin d → Fin n) × List (Fin d → Fin n)))
      (a₀ : Option (List (List (Fin d → Fin n) × List (Fin d → Fin n)) ×
        List (ℤ × (Fin d → Fin n))))
      (d₀ w₀), a₀ = some (d₀, w₀) →
      ∀ d₁ w₁, l'.foldl stepFn a₀ = some (d₁, w₁) → ∀ y ∈ d₀, y ∈ d₁ := by
    intro l'
    induction l' with
    | nil =>
      intro a₀ d₀ w₀ ha d₁ w₁ hfl y hy
      rw [ha, List.foldl_nil] at hfl
      rcases Prod.mk.inj (Option.some.inj hfl) with ⟨rfl, rfl⟩
      exact hy
    | cons z l' ihl =>
      intro a₀ d₀ w₀ ha d₁ w₁ hfl y hy
      rw [List.foldl_cons, ha] at hfl
      simp only [stepFn, multilinearSepStepP, Prog.run_bind] at hfl
      cases hz1 : (findSepExpFromApproxP n d prec sepK c z.1 z.2).run O with
      | none =>
        rw [hz1] at hfl
        exact absurd hfl (hnil l' d₁ w₁)
      | some ez =>
        rw [hz1] at hfl
        dsimp only at hfl
        rw [Prog.run_bind] at hfl
        cases hz2 : (findGreedyWeightFromApproxP n d prec sepK c (d₀ ++ [z]) w₀ ez).run O with
        | none =>
          rw [hz2] at hfl
          exact absurd hfl (hnil l' d₁ w₁)
        | some lamz =>
          rw [hz2] at hfl
          dsimp only at hfl
          rw [Prog.run_pure'] at hfl
          exact ihl _ (d₀ ++ [z]) (w₀ ++ [(lamz, ez)]) rfl d₁ w₁ hfl y
            (List.mem_append_left _ hy)
  have hinv : ∀ (l : List (List (Fin d → Fin n) × List (Fin d → Fin n)))
      (acc : Option (List (List (Fin d → Fin n) × List (Fin d → Fin n)) × List (ℤ × (Fin d → Fin n)))),
      (∀ done ws₀, acc = some (done, ws₀) →
        ws₀.length = done.length ∧
        (∀ q ∈ ws₀, q.1.natAbs ≤ pairs.length) ∧
        (done.length + l.length = pairs.length) ∧
        (∀ p ∈ done, (checkPairSepP prec sepK c
          (comboMultilinearSLP n d ws₀ p.1) (comboMultilinearSLP n d ws₀ p.2)).run O = true)) →
      ∀ done ws₁,
        l.foldl stepFn acc = some (done, ws₁) →
        ws₁.length = pairs.length ∧
        (∀ q ∈ ws₁, q.1.natAbs ≤ pairs.length) ∧
        (∀ p ∈ l, p ∈ done) ∧
        (∀ p ∈ done, (checkPairSepP prec sepK c
          (comboMultilinearSLP n d ws₁ p.1) (comboMultilinearSLP n d ws₁ p.2)).run O = true) := by
    intro l
    induction l with
    | nil =>
      intro acc hacc done ws₁ h
      obtain ⟨h1, h2, h3, h4⟩ := hacc done ws₁ h
      simp only [List.length_nil, add_zero] at h3
      exact ⟨h1.trans h3, h2, fun _ hm => absurd hm List.not_mem_nil, h4⟩
    | cons x l ih =>
      intro acc hacc done ws₁ h
      rw [List.foldl_cons] at h
      have hsub : ∀ done' ws',
          stepFn acc x = some (done', ws') →
            ws'.length = done'.length ∧
            (∀ q ∈ ws', q.1.natAbs ≤ pairs.length) ∧
            (done'.length + l.length = pairs.length) ∧
            x ∈ done' ∧
            (∀ p ∈ done', (checkPairSepP prec sepK c
              (comboMultilinearSLP n d ws' p.1) (comboMultilinearSLP n d ws' p.2)).run O = true) := by
        intro done' ws' hstep
        cases acc with
        | none => simp [stepFn, multilinearSepStepP] at hstep
        | some pr =>
          rcases pr with ⟨d₀, ws₀⟩
          obtain ⟨hdlen, hq0, htot, -⟩ := hacc d₀ ws₀ rfl
          simp only [stepFn, multilinearSepStepP, Prog.run_bind] at hstep
          cases hme : (findSepExpFromApproxP n d prec sepK c x.1 x.2).run O with
          | none => simp [hme] at hstep
          | some e =>
            rw [hme] at hstep
            dsimp only at hstep
            rw [Prog.run_bind] at hstep
            cases hml : (findGreedyWeightFromApproxP n d prec sepK c (d₀ ++ [x]) ws₀ e).run O with
            | none => simp [hml] at hstep
            | some lam =>
              rw [hml] at hstep
              dsimp only at hstep
              simp only [Prog.run_pure', Option.some.injEq, Prod.mk.injEq] at hstep
              obtain ⟨rfl, rfl⟩ := hstep
              obtain ⟨hmem, hchk⟩ := findGreedyWeightFromApproxP_sound n d prec sepK c
                (d₀ ++ [x]) ws₀ e lam hml
              have hlam_le : lam.natAbs ≤ pairs.length := by
                simp only [List.mem_map, List.mem_range] at hmem
                obtain ⟨k, hk, rfl⟩ := hmem
                change k ≤ pairs.length
                have hk' : k ≤ d₀.length + 1 := by
                  simp only [List.length_append, List.length_singleton] at hk; omega
                have : d₀.length + 1 ≤ pairs.length := by
                  simp only [List.length_cons] at htot; omega
                omega
              refine ⟨by simp [hdlen], ?_, ?_, by simp, hchk⟩
              · intro q hq
                rcases List.mem_append.1 hq with hq | hq
                · exact hq0 q hq
                · simp only [List.mem_singleton] at hq
                  subst hq
                  exact hlam_le
              · simp only [List.length_append, List.length_singleton]
                simp only [List.length_cons] at htot
                omega
      have hsub' : ∀ done' ws',
          stepFn acc x = some (done', ws') →
            ws'.length = done'.length ∧ (∀ q ∈ ws', q.1.natAbs ≤ pairs.length) ∧
              done'.length + l.length = pairs.length ∧
              (∀ p ∈ done', (checkPairSepP prec sepK c
                (comboMultilinearSLP n d ws' p.1) (comboMultilinearSLP n d ws' p.2)).run O = true) :=
        fun d' w' hw => let r := hsub d' w' hw; ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.2⟩
      obtain ⟨h1, h2, hin, h4⟩ := ih _ hsub' done ws₁ h
      refine ⟨h1, h2, fun p hp => ?_, h4⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · cases heq_p : stepFn acc p with
        | none =>
          have hfp : (l.foldl stepFn none) = some (done, ws₁) := by
            change l.foldl stepFn (stepFn acc p) = _ at h
            rwa [heq_p] at h
          exact absurd hfp (hnil l done ws₁)
        | some pr =>
          rcases pr with ⟨dx, wx⟩
          have hp_in := (hsub dx wx heq_p).2.2.2.1
          exact hmono l _ dx wx heq_p done ws₁ h p hp_in
      · exact hin p hp
  cases hres : pairs.foldl stepFn (some ([], [])) with
  | none =>
    have hres' : pairs.foldl (fun acc p => (multilinearSepStepP n d prec sepK c acc p).run O)
        (some ([], [])) = none := hres
    rw [hres'] at hws
    simp at hws
  | some pr =>
    rcases pr with ⟨done, ws₁⟩
    have hres' : pairs.foldl (fun acc p => (multilinearSepStepP n d prec sepK c acc p).run O)
        (some ([], [])) = some (done, ws₁) := hres
    rw [hres'] at hws
    simp only [Option.map_some, Option.some.injEq] at hws
    subst hws
    obtain ⟨h1, h2, h3, h4⟩ := hinv pairs (some ([], [])) (fun done ws₀ ha => by
      rcases Prod.mk.inj (Option.some.inj ha) with ⟨hdone, hws0⟩
      rw [← hdone, ← hws0]
      exact ⟨rfl, fun _ hm => absurd hm List.not_mem_nil, by simp, fun _ hm => absurd hm List.not_mem_nil⟩) done ws₁ hres
    exact ⟨h1, h2, fun p hp => h4 p (h3 p hp)⟩

/-- Unconditional soundness of `multilinearSepWithPrecP`: whenever it outputs `some ws`,
`comboMultilinearSLP` separates every pair `(S₁, S₂) ∈ pairs` at `ℓ`, provided `prec` exceeds
the `comboErrExp` error threshold. -/
theorem multilinearSepWithPrecP_sound {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (d prec sepK : ℕ)
    (pairs : List (List (Fin d → Fin f.natDegree) × List (Fin d → Fin f.natDegree)))
    (ws : List (ℤ × (Fin d → Fin f.natDegree)))
    (hws : (multilinearSepWithPrecP f a d prec sepK pairs).run O = some ws)
    (hprec : sepK + 3 +
      comboErrExp f.natDegree d (max 1 pairs.length) (max 1 pairs.length)
        (maxPairLen pairs) (polySize f) ≤ prec) :
    ws.length = pairs.length ∧
    (∀ q ∈ ws, q.1.natAbs ≤ pairs.length) ∧
    ∀ p ∈ pairs,
      slpVal ℓ (comboMultilinearSLP f.natDegree d ws p.1) ≠
        slpVal ℓ (comboMultilinearSLP f.natDegree d ws p.2) := by
  simp only [multilinearSepWithPrecP, Prog.run_bind] at hws
  obtain ⟨hlen, hq, hchk⟩ := multilinearSepFromApproxP_spec f.natDegree d prec sepK _ pairs ws hws
  refine ⟨hlen, hq, fun p hp => ?_⟩
  have hL := maxPairLen_spec pairs p hp
  have hM : ws.length ≤ max 1 pairs.length := le_trans (le_of_eq hlen) (le_max_right _ _)
  have hW : ∀ q ∈ ws, q.1.natAbs ≤ max 1 pairs.length :=
    fun q hq0 => (hq q hq0).trans (le_max_right _ _)
  have he₁ := evalApprox_err_of_combo hO hg d (max 1 pairs.length) (max 1 pairs.length)
    (maxPairLen pairs) prec sepK ws p.1 hM hW hL.1 hprec
  have he₂ := evalApprox_err_of_combo hO hg d (max 1 pairs.length) (max 1 pairs.length)
    (maxPairLen pairs) prec sepK ws p.2 hM hW hL.2 hprec
  exact checkPairSepP_sound hO prec sepK _ _ he₁ he₂ (hchk p hp)

/-- Unconditional soundness of `multilinearSepP`. -/
theorem multilinearSepP_sound {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (d : ℕ)
    (pairs : List (List (Fin d → Fin f.natDegree) × List (Fin d → Fin f.natDegree)))
    (ws : List (ℤ × (Fin d → Fin f.natDegree)))
    (hws : (multilinearSepP f a d pairs).run O = some ws) :
    ws.length = pairs.length ∧
    (∀ q ∈ ws, q.1.natAbs ≤ pairs.length) ∧
    ∀ p ∈ pairs,
      slpVal ℓ (comboMultilinearSLP f.natDegree d ws p.1) ≠
        slpVal ℓ (comboMultilinearSLP f.natDegree d ws p.2) :=
  multilinearSepWithPrecP_sound hO hg d _ _ pairs ws hws le_rfl

/-- Completeness of `multilinearSepP` for `Gal`-invariant distinct tuple sets:
`multilinearSepP` always returns `some ws` whose `comboMultilinearSLP` separates every pair. -/
theorem multilinearSepP_complete {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (d : ℕ)
    (pairs : List (List (Fin d → Fin f.natDegree) × List (Fin d → Fin f.natDegree)))
    (hnd : ∀ p ∈ pairs, p.1.Nodup ∧ p.2.Nodup)
    (hne : ∀ p ∈ pairs, p.1.toFinset ≠ p.2.toFinset)
    (hgal : ∀ p ∈ pairs, ∀ π ∈ GalLab f ℓ, TupleSetStable p.1 π ∧ TupleSetStable p.2 π) :
    ∃ ws : List (ℤ × (Fin d → Fin f.natDegree)),
      (multilinearSepP f a d pairs).run O = some ws ∧
      ws.length = pairs.length ∧
      (∀ q ∈ ws, q.1.natAbs ≤ pairs.length) ∧
      ∀ p ∈ pairs,
        slpVal ℓ (comboMultilinearSLP f.natDegree d ws p.1) ≠
          slpVal ℓ (comboMultilinearSLP f.natDegree d ws p.2) := by
  set M := max 1 pairs.length
  set L := maxPairLen pairs
  set V := comboValExp f.natDegree d M M L (polySize f)
  set sepK := (V + 2) * 4
  set prec := sepK + 3 + comboErrExp f.natDegree d M M L (polySize f)
  set c := (labApproxP f a prec).run O
  have hMpos : 1 ≤ M := le_max_left _ _
  have hroot : ∀ k, ‖(ℓ k : ℂ)‖ ≤ 2 ^ polySize f := fun k => norm_root_le hg.1 (ℓ k).2
  have hℓinj : Function.Injective (fun i : Fin f.natDegree => (ℓ i : ℂ)) :=
    fun i j hij => ℓ.injective (Subtype.ext hij)
  have hsep_gal : ∀ (E₁ E₂ : SLP f.natDegree),
      ‖slpVal ℓ E₁‖ ≤ 2 ^ V → ‖slpVal ℓ E₂‖ ≤ 2 ^ V →
      ‖toC (E₁.evalApprox prec fun i => c.getD i (0, 0)) - slpVal ℓ E₁‖ ≤ ((2 : ℝ) ^ (sepK + 3))⁻¹ →
      ‖toC (E₂.evalApprox prec fun i => c.getD i (0, 0)) - slpVal ℓ E₂‖ ≤ ((2 : ℝ) ^ (sepK + 3))⁻¹ →
      (∀ π ∈ GalLab f ℓ, slpVal ℓ (E₁.relabel π) = slpVal ℓ E₁ ∧ slpVal ℓ (E₂.relabel π) = slpVal ℓ E₂) →
      slpVal ℓ E₁ ≠ slpVal ℓ E₂ →
      (checkPairSepP prec sepK c E₁ E₂).run O = true := by
    intro E₁ E₂ hv₁ hv₂ he₁ he₂ hst hneE
    let F : Unit → MvPolynomial (Fin f.natDegree) ℤ :=
      fun _ => E₁.toMvPolynomial - E₂.toMvPolynomial
    have hFv : exprVal ℓ (F ()) = slpVal ℓ E₁ - slpVal ℓ E₂ := by
      simp [F, exprVal, slpVal_eq_exprVal]
    have hFst : ∀ π ∈ GalLab f ℓ, ∀ _ : Unit, ∃ _ : Unit,
        exprVal ℓ (MvPolynomial.rename π (F ())) = exprVal ℓ (F ()) := by
      intro π hπ _
      refine ⟨(), ?_⟩
      rw [hFv]
      simp only [F, map_sub]
      rw [show exprVal ℓ (MvPolynomial.rename π E₁.toMvPolynomial -
          MvPolynomial.rename π E₂.toMvPolynomial) =
          exprVal ℓ (MvPolynomial.rename π E₁.toMvPolynomial) -
          exprVal ℓ (MvPolynomial.rename π E₂.toMvPolynomial) by simp [exprVal],
        ← slpVal_relabel_eq_exprVal_rename, ← slpVal_relabel_eq_exprVal_rename,
        (hst π hπ).1, (hst π hπ).2]
    have hB1 : (1 : ℝ) ≤ 2 ^ (V + 1) := one_le_pow₀ (by norm_num)
    have hFB : ∀ _ : Unit, ‖exprVal ℓ (F ())‖ ≤ 2 ^ (V + 1) := fun _ => by
      rw [hFv, pow_succ]
      linarith [norm_sub_le (slpVal ℓ E₁) (slpVal ℓ E₂), hv₁, hv₂]
    have hsep := stable_sep hg.1 ℓ F hFst hB1 hFB () (by rw [hFv]; exact sub_ne_zero.2 hneE)
    rw [hFv, Fintype.card_unit] at hsep
    have hpow_eq : ((2 * (2 : ℝ) ^ (V + 1)) ^ ((1 + 1) ^ 2))⁻¹ = ((2 : ℝ) ^ sepK)⁻¹ := by
      congr 1
      rw [← pow_succ', ← pow_mul]
      congr 1
    have hsep_pow : ((2 : ℝ) ^ sepK)⁻¹ ≤ ‖slpVal ℓ E₁ - slpVal ℓ E₂‖ := by
      rwa [← hpow_eq]
    exact checkPairSepP_complete hO prec sepK E₁ E₂ he₁ he₂ hsep_pow
  -- Prove foldl never returns `none` when fed valid prefixes of `pairs`
  let stepFn := fun acc p => (multilinearSepStepP f.natDegree d prec sepK c acc p).run O
  have hfold : ∀ (l : List (List (Fin d → Fin f.natDegree) × List (Fin d → Fin f.natDegree)))
      (done : List (List (Fin d → Fin f.natDegree) × List (Fin d → Fin f.natDegree)))
      (ws : List (ℤ × (Fin d → Fin f.natDegree))),
      (∀ p ∈ l, p ∈ pairs) →
      (∀ p ∈ done, p ∈ pairs) →
      done.length + l.length ≤ pairs.length →
      ws.length = done.length →
      (∀ q ∈ ws, q.1.natAbs ≤ pairs.length) →
      (∀ p ∈ done,
        slpVal ℓ (comboMultilinearSLP f.natDegree d ws p.1) ≠
          slpVal ℓ (comboMultilinearSLP f.natDegree d ws p.2)) →
      (l.foldl stepFn (some (done, ws))).isSome = true := by
    intro l
    induction l with
    | nil => intro done ws _ _ _ _ _ _; simp
    | cons p l ih =>
      intro done ws hl hd hlen hws_len hq hdone_sep
      rw [List.foldl_cons]
      have hp_in : p ∈ pairs := hl p List.mem_cons_self
      have hL_p := maxPairLen_spec pairs p hp_in
      have hnd_p := hnd p hp_in
      have hne_p := hne p hp_in
      -- Step 1: findSepExpFromApproxP succeeds on `p`
      obtain ⟨e₀, he₀⟩ := multilinear_sep_exists (fun i => (ℓ i : ℂ)) hℓinj
        p.1.toFinset p.2.toFinset hne_p
      have hval_e0 : slpVal ℓ (multilinearSumSLP f.natDegree d e₀ p.1) ≠
          slpVal ℓ (multilinearSumSLP f.natDegree d e₀ p.2) := by
        change (multilinearSumSLP f.natDegree d e₀ p.1).eval (fun i => (ℓ i : ℂ)) ≠
          (multilinearSumSLP f.natDegree d e₀ p.2).eval (fun i => (ℓ i : ℂ))
        rw [eval_multilinearSumSLP_nodup e₀ hnd_p.1, eval_multilinearSumSLP_nodup e₀ hnd_p.2]
        exact he₀
      have hgal_e0 : ∀ π ∈ GalLab f ℓ,
          slpVal ℓ ((multilinearSumSLP f.natDegree d e₀ p.1).relabel π) =
            slpVal ℓ (multilinearSumSLP f.natDegree d e₀ p.1) ∧
          slpVal ℓ ((multilinearSumSLP f.natDegree d e₀ p.2).relabel π) =
            slpVal ℓ (multilinearSumSLP f.natDegree d e₀ p.2) := by
        intro π hπ
        have hrel := fun (S : List (Fin d → Fin f.natDegree)) (hsnd : S.Nodup)
            (hst : TupleSetStable S π) => by
          have h1 := slpVal_relabel_comboMultilinear (ℓ := ℓ) [(1, e₀)] hsnd π hst
          change ((comboMultilinearSLP f.natDegree d [(1, e₀)] S).relabel π).eval _ = _ at h1
          change ((multilinearSumSLP f.natDegree d e₀ S).relabel π).eval (fun i => (ℓ i : ℂ)) =
            (multilinearSumSLP f.natDegree d e₀ S).eval (fun i => (ℓ i : ℂ))
          rw [eval_relabel_eq, eval_multilinearSumSLP_nodup e₀ hsnd,
            eval_multilinearSumSLP_nodup e₀ hsnd]
          rw [eval_relabel_eq, eval_comboMultilinearSLP_nodup [(1, e₀)] hsnd] at h1
          simpa [slpVal, eval_comboMultilinearSLP_nodup [(1, e₀)] hsnd] using h1
        exact ⟨hrel p.1 hnd_p.1 (hgal p hp_in π hπ).1, hrel p.2 hnd_p.2 (hgal p hp_in π hπ).2⟩
      have hsep_e0 := hsep_gal (multilinearSumSLP f.natDegree d e₀ p.1)
        (multilinearSumSLP f.natDegree d e₀ p.2)
        (norm_eval_multilinearSumSLP_le e₀ p.1 hMpos hMpos hL_p.1 _ hroot)
        (norm_eval_multilinearSumSLP_le e₀ p.2 hMpos hMpos hL_p.2 _ hroot)
        (evalApprox_err_of_multilinearSum hO hg d M M L prec sepK e₀ p.1 hL_p.1 le_rfl)
        (evalApprox_err_of_multilinearSum hO hg d M M L prec sepK e₀ p.2 hL_p.2 le_rfl)
        hgal_e0 hval_e0
      have hfind_e : ((findSepExpFromApproxP f.natDegree d prec sepK c p.1 p.2).run O).isSome = true :=
        findSepExpFromApproxP_complete f.natDegree d prec sepK c p.1 p.2 ⟨e₀, hsep_e0⟩
      cases hme : (findSepExpFromApproxP f.natDegree d prec sepK c p.1 p.2).run O with
      | none => simp [hme] at hfind_e
      | some e =>
        have he_chk := findSepExpFromApproxP_sound f.natDegree d prec sepK c p.1 p.2 e hme
        have he_sep : slpVal ℓ (multilinearSumSLP f.natDegree d e p.1) ≠
            slpVal ℓ (multilinearSumSLP f.natDegree d e p.2) :=
          checkPairSepP_sound hO prec sepK _ _
            (evalApprox_err_of_multilinearSum hO hg d M M L prec sepK e p.1 hL_p.1 le_rfl)
            (evalApprox_err_of_multilinearSum hO hg d M M L prec sepK e p.2 hL_p.2 le_rfl)
            he_chk
        -- Step 2: findGreedyWeightFromApproxP succeeds by pigeonhole on targets = done ++ [p]
        let targets := done ++ [p]
        have htargets_in : ∀ q ∈ targets, q ∈ pairs := fun q hq0 => by
          rcases List.mem_append.1 hq0 with hq0 | hq0
          · exact hd q hq0
          · simp only [List.mem_singleton] at hq0; subst hq0; exact hp_in
        have hpig : ∃ k ∈ Finset.range (targets.length + 1), ∀ q ∈ targets,
            slpVal ℓ (comboMultilinearSLP f.natDegree d (ws ++ [(Int.ofNat k, e)]) q.1) ≠
              slpVal ℓ (comboMultilinearSLP f.natDegree d (ws ++ [(Int.ofNat k, e)]) q.2) := by
          have heval_append : ∀ (S : List (Fin d → Fin f.natDegree)) (k : ℕ),
              slpVal ℓ (comboMultilinearSLP f.natDegree d (ws ++ [(Int.ofNat k, e)]) S) =
                slpVal ℓ (comboMultilinearSLP f.natDegree d ws S) +
                  (k : ℂ) * slpVal ℓ (multilinearSumSLP f.natDegree d e S) := by
            intro S k
            change (comboMultilinearSLP f.natDegree d (ws ++ [(Int.ofNat k, e)]) S).eval _ =
              (comboMultilinearSLP f.natDegree d ws S).eval _ +
                (k : ℂ) * (multilinearSumSLP f.natDegree d e S).eval _
            simp only [eval_comboMultilinearSLP, eval_multilinearSumSLP, List.map_append,
              List.sum_append, List.map_singleton, List.sum_singleton]
            simp
          let bad : (List (Fin d → Fin f.natDegree) × List (Fin d → Fin f.natDegree)) → Finset ℕ :=
            fun q => (Finset.range (targets.length + 1)).filter fun k =>
              slpVal ℓ (comboMultilinearSLP f.natDegree d ws q.1) -
                slpVal ℓ (comboMultilinearSLP f.natDegree d ws q.2) +
                (k : ℂ) * (slpVal ℓ (multilinearSumSLP f.natDegree d e q.1) -
                  slpVal ℓ (multilinearSumSLP f.natDegree d e q.2)) = 0
          have hbad_card : ∀ q ∈ targets, (bad q).card ≤ 1 := by
            intro q hq0
            rw [Finset.card_le_one]
            intro k₁ hk₁ k₂ hk₂
            simp only [bad, Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
            have hq_nz : slpVal ℓ (comboMultilinearSLP f.natDegree d ws q.1) -
                  slpVal ℓ (comboMultilinearSLP f.natDegree d ws q.2) ≠ 0 ∨
                slpVal ℓ (multilinearSumSLP f.natDegree d e q.1) -
                  slpVal ℓ (multilinearSumSLP f.natDegree d e q.2) ≠ 0 := by
              rcases List.mem_append.1 hq0 with hq0 | hq0
              · exact Or.inl (sub_ne_zero.2 (hdone_sep q hq0))
              · simp only [List.mem_singleton] at hq0; subst hq0
                exact Or.inr (sub_ne_zero.2 he_sep)
            by_contra hkne
            have hsub0 : ((k₁ : ℂ) - (k₂ : ℂ)) *
                (slpVal ℓ (multilinearSumSLP f.natDegree d e q.1) -
                  slpVal ℓ (multilinearSumSLP f.natDegree d e q.2)) = 0 := by
              linear_combination hk₁.2 - hk₂.2
            have hk_ne : ((k₁ : ℂ) - (k₂ : ℂ)) ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne hkne)
            rcases mul_eq_zero.1 hsub0 with hkz | hb0
            · exact hk_ne hkz
            · rcases hq_nz with ha0 | hb_nz
              · rw [hb0, mul_zero, add_zero] at hk₁
                exact ha0 hk₁.2
              · exact hb_nz hb0
          let allBad : Finset ℕ := targets.toFinset.biUnion bad
          have hallBad_card : allBad.card < (Finset.range (targets.length + 1)).card := by
            calc allBad.card ≤ ∑ q ∈ targets.toFinset, (bad q).card := Finset.card_biUnion_le
              _ ≤ ∑ _q ∈ targets.toFinset, 1 := Finset.sum_le_sum fun q hq0 =>
                    hbad_card q (List.mem_toFinset.1 hq0)
              _ = targets.toFinset.card := by simp
              _ ≤ targets.length := List.toFinset_card_le targets
              _ < (Finset.range (targets.length + 1)).card := by simp
          obtain ⟨k, hk_range, hk_not_bad⟩ :=
            Finset.exists_mem_notMem_of_card_lt_card hallBad_card
          refine ⟨k, hk_range, fun q hq0 => ?_⟩
          have hk_nb : k ∉ bad q := fun hmem =>
            hk_not_bad (Finset.mem_biUnion.2 ⟨q, List.mem_toFinset.2 hq0, hmem⟩)
          simp only [bad, Finset.mem_filter, hk_range, true_and] at hk_nb
          rw [sub_ne_zero.symm]
          have hdiff : slpVal ℓ (comboMultilinearSLP f.natDegree d (ws ++ [(Int.ofNat k, e)]) q.1) -
                slpVal ℓ (comboMultilinearSLP f.natDegree d (ws ++ [(Int.ofNat k, e)]) q.2) =
              slpVal ℓ (comboMultilinearSLP f.natDegree d ws q.1) -
                slpVal ℓ (comboMultilinearSLP f.natDegree d ws q.2) +
                (k : ℂ) * (slpVal ℓ (multilinearSumSLP f.natDegree d e q.1) -
                  slpVal ℓ (multilinearSumSLP f.natDegree d e q.2)) := by
            rw [heval_append, heval_append]; ring
          rwa [hdiff]
        obtain ⟨k₀, hk₀_mem, hk₀_sep⟩ := hpig
        have hk₀_le : k₀ ≤ pairs.length := by
          rw [Finset.mem_range] at hk₀_mem
          have htlen : targets.length = done.length + 1 := by simp [targets]
          simp only [List.length_cons] at hlen
          omega
        have hchk_all : (checkWeightAllP f.natDegree d prec sepK c targets
            (ws ++ [(Int.ofNat k₀, e)])).run O = true := by
          rw [checkWeightAllP_iff]
          intro q hq0
          have hqin := htargets_in q hq0
          have hLq := maxPairLen_spec pairs q hqin
          have hnd_q := hnd q hqin
          have hws_len' : (ws ++ [(Int.ofNat k₀, e)]).length ≤ M := by
            simp only [List.length_append, List.length_singleton, hws_len]
            simp only [List.length_cons] at hlen
            exact le_trans (by omega) (le_max_right 1 pairs.length)
          have hW' : ∀ r ∈ ws ++ [(Int.ofNat k₀, e)], r.1.natAbs ≤ M := by
            intro r hr
            rcases List.mem_append.1 hr with hr | hr
            · exact (hq r hr).trans (le_max_right _ _)
            · simp only [List.mem_singleton] at hr; subst hr
              change k₀ ≤ M
              exact hk₀_le.trans (le_max_right _ _)
          have hgal_q : ∀ π ∈ GalLab f ℓ,
              slpVal ℓ ((comboMultilinearSLP f.natDegree d (ws ++ [(Int.ofNat k₀, e)]) q.1).relabel π) =
                slpVal ℓ (comboMultilinearSLP f.natDegree d (ws ++ [(Int.ofNat k₀, e)]) q.1) ∧
              slpVal ℓ ((comboMultilinearSLP f.natDegree d (ws ++ [(Int.ofNat k₀, e)]) q.2).relabel π) =
                slpVal ℓ (comboMultilinearSLP f.natDegree d (ws ++ [(Int.ofNat k₀, e)]) q.2) :=
            fun π hπ =>
              ⟨slpVal_relabel_comboMultilinear _ hnd_q.1 π (hgal q hqin π hπ).1,
               slpVal_relabel_comboMultilinear _ hnd_q.2 π (hgal q hqin π hπ).2⟩
          exact hsep_gal _ _
            (norm_eval_comboMultilinearSLP_le _ q.1 hws_len' hW' hLq.1 _ hroot)
            (norm_eval_comboMultilinearSLP_le _ q.2 hws_len' hW' hLq.2 _ hroot)
            (evalApprox_err_of_combo hO hg d M M L prec sepK _ q.1 hws_len' hW' hLq.1 le_rfl)
            (evalApprox_err_of_combo hO hg d M M L prec sepK _ q.2 hws_len' hW' hLq.2 le_rfl)
            hgal_q (hk₀_sep q hq0)
        have hfind_lam : ((findGreedyWeightFromApproxP f.natDegree d prec sepK c targets ws e).run O).isSome =
            true :=
          findGreedyWeightFromApproxP_complete f.natDegree d prec sepK c targets ws e
            ⟨Int.ofNat k₀, List.mem_map.2 ⟨k₀, List.mem_range.2 (Finset.mem_range.1 hk₀_mem), rfl⟩, hchk_all⟩
        cases hml : (findGreedyWeightFromApproxP f.natDegree d prec sepK c targets ws e).run O with
        | none => simp [hml] at hfind_lam
        | some lam =>
          obtain ⟨hmem_lam, hchk_lam⟩ := findGreedyWeightFromApproxP_sound f.natDegree d prec sepK c
            targets ws e lam hml
          have hlam_le : lam.natAbs ≤ pairs.length := by
            simp only [List.mem_map, List.mem_range] at hmem_lam
            obtain ⟨k, hk, rfl⟩ := hmem_lam
            have htlen : targets.length = done.length + 1 := by simp [targets]
            simp only [List.length_cons] at hlen
            change k ≤ pairs.length
            omega
          have hstep_eq : stepFn (some (done, ws)) p = some (targets, ws ++ [(lam, e)]) := by
            simp only [stepFn, multilinearSepStepP, Prog.run_bind, hme]
            rw [hml]
            rfl
          rw [hstep_eq]
          refine ih targets (ws ++ [(lam, e)]) (fun r hr => hl r (List.mem_cons_of_mem _ hr))
            htargets_in (by simp [targets]; simp only [List.length_cons] at hlen; omega)
            (by simp [targets, hws_len]) ?_ ?_
          · intro r hr
            rcases List.mem_append.1 hr with hr | hr
            · exact hq r hr
            · simp only [List.mem_singleton] at hr; subst hr; exact hlam_le
          · intro q hq0
            have hqin := htargets_in q hq0
            have hLq := maxPairLen_spec pairs q hqin
            have hws_len'' : (ws ++ [(lam, e)]).length ≤ M := by
              simp only [List.length_append, List.length_singleton, hws_len]
              simp only [List.length_cons] at hlen
              exact le_trans (by omega) (le_max_right 1 pairs.length)
            have hW'' : ∀ r ∈ ws ++ [(lam, e)], r.1.natAbs ≤ M := by
              intro r hr
              rcases List.mem_append.1 hr with hr | hr
              · exact (hq r hr).trans (le_max_right _ _)
              · simp only [List.mem_singleton] at hr; subst hr; exact hlam_le.trans (le_max_right _ _)
            exact checkPairSepP_sound hO prec sepK _ _
              (evalApprox_err_of_combo hO hg d M M L prec sepK _ q.1 hws_len'' hW'' hLq.1 le_rfl)
              (evalApprox_err_of_combo hO hg d M M L prec sepK _ q.2 hws_len'' hW'' hLq.2 le_rfl)
              (hchk_lam q hq0)
  have hsome : ((multilinearSepP f a d pairs).run O).isSome = true := by
    simp only [multilinearSepP, multilinearSepWithPrecP, multilinearSepFromApproxP,
      Prog.run_bind, Prog.run_pure', run_foldlM]
    have h1 := hfold pairs [] [] (fun _ hp => hp) (fun _ hp => absurd hp List.not_mem_nil)
      (by simp) rfl (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
    cases hfl : pairs.foldl stepFn (some ([], [])) with
    | none => simp [hfl] at h1
    | some _ => simp
  cases hres : (multilinearSepP f a d pairs).run O with
  | none => simp [hres] at hsome
  | some ws =>
    obtain ⟨h1, h2, h3⟩ := multilinearSepP_sound hO hg d pairs ws hres
    exact ⟨ws, rfl, h1, h2, h3⟩

/-- Unconditional soundness of `multilinearSepFamilyP`. -/
theorem multilinearSepFamilyP_sound {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (d M : ℕ)
    (pairs : List (List (Fin d → Fin f.natDegree) × List (Fin d → Fin f.natDegree)))
    (ws : List (ℤ × (Fin d → Fin f.natDegree)))
    (hws : (multilinearSepFamilyP f a d M pairs).run O = some ws) :
    ws.length = pairs.length ∧
    (∀ q ∈ ws, q.1.natAbs ≤ pairs.length) ∧
    ∀ p ∈ pairs,
      slpVal ℓ (comboMultilinearSLP f.natDegree d ws p.1) ≠
        slpVal ℓ (comboMultilinearSLP f.natDegree d ws p.2) :=
  multilinearSepWithPrecP_sound hO hg d _ _ pairs ws hws le_rfl

/-- Completeness of `multilinearSepFamilyP` when `GalLab f ℓ` permutes an `M`-element family
`fam` containing all sets in `pairs` (without requiring each individual set to satisfy
`TupleSetStable`). -/
theorem multilinearSepFamilyP_complete {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (d M : ℕ)
    (fam : List (List (Fin d → Fin f.natDegree)))
    (pairs : List (List (Fin d → Fin f.natDegree) × List (Fin d → Fin f.natDegree)))
    (hfam_len : fam.length ≤ M)
    (hfam_nd : ∀ S ∈ fam, S.Nodup)
    (hfam_le : ∀ S ∈ fam, S.length ≤ maxPairLen pairs)
    (hpairs_mem : ∀ p ∈ pairs, p.1 ∈ fam ∧ p.2 ∈ fam)
    (hne : ∀ p ∈ pairs, p.1.toFinset ≠ p.2.toFinset)
    (hgal : ∀ π ∈ GalLab f ℓ, TupleFamilyStable fam π) :
    ∃ ws : List (ℤ × (Fin d → Fin f.natDegree)),
      (multilinearSepFamilyP f a d M pairs).run O = some ws ∧
      ws.length = pairs.length ∧
      (∀ q ∈ ws, q.1.natAbs ≤ pairs.length) ∧
      ∀ p ∈ pairs,
        slpVal ℓ (comboMultilinearSLP f.natDegree d ws p.1) ≠
          slpVal ℓ (comboMultilinearSLP f.natDegree d ws p.2) := by
  set Mc := max 1 pairs.length
  set L := maxPairLen pairs
  set V := comboValExp f.natDegree d Mc Mc L (polySize f)
  set sepK := (V + 1) * (M * M)
  set prec := sepK + 3 + comboErrExp f.natDegree d Mc Mc L (polySize f)
  set c := (labApproxP f a prec).run O
  have hMpos : 1 ≤ Mc := le_max_left _ _
  have hroot : ∀ k, ‖(ℓ k : ℂ)‖ ≤ 2 ^ polySize f := fun k => norm_root_le hg.1 (ℓ k).2
  have hℓinj : Function.Injective (fun i : Fin f.natDegree => (ℓ i : ℂ)) :=
    fun i j hij => ℓ.injective (Subtype.ext hij)
  have hsep_fam : ∀ (E : Fin fam.length → SLP f.natDegree),
      (∀ k, ‖slpVal ℓ (E k)‖ ≤ 2 ^ V) →
      (∀ k, ‖toC ((E k).evalApprox prec fun i => c.getD i (0, 0)) - slpVal ℓ (E k)‖ ≤
        ((2 : ℝ) ^ (sepK + 3))⁻¹) →
      (∀ π ∈ GalLab f ℓ, ∀ k, ∃ k', slpVal ℓ ((E k).relabel π) = slpVal ℓ (E k')) →
      ∀ i j : Fin fam.length, slpVal ℓ (E i) ≠ slpVal ℓ (E j) →
      (checkPairSepP prec sepK c (E i) (E j)).run O = true := by
    intro E hV herr hst i j hneE
    classical
    let Lf := rootField (fQ f) ℂ
    have hsep_f : (fQ f).Separable := (irreducible_map_rat hg.1.isPrimitive hg.2.1).separable
    have : IsGalois ℚ Lf := isGalois_adjoin_rootSet (fQ f) hsep_f (IsAlgClosed.splits _)
    have : FiniteDimensional ℚ Lf := finiteDimensional_adjoin_rootSet (fQ f) (IsAlgClosed.splits _)
    let Eset : Finset ℂ := Finset.univ.image fun k => slpVal ℓ (E k)
    have hEL : ∀ e ∈ Eset, e ∈ Lf := by
      intro e he
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 he
      rw [slpVal_eq_exprVal]
      exact exprVal_mem_rootField ℓ (E k).toMvPolynomial
    have hcc : ConjClosed Eset := by
      rw [conjClosed_iff_galStable Lf hEL]
      intro σ x hx
      obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hx
      have hxk : x = MvPolynomial.aeval (labL ℓ) (E k).toMvPolynomial := by
        apply Subtype.ext
        rw [coe_aeval_labL, ← slpVal_eq_exprVal]
        exact hk.symm
      rw [hxk, algEquiv_aeval_labL, coe_aeval_labL]
      obtain ⟨k', hk'⟩ := hst _ (permOfAut_mem (fQ f) ℂ ℓ σ) k
      rw [← slpVal_relabel_eq_exprVal_rename, hk']
      exact Finset.mem_image.2 ⟨k', Finset.mem_univ _, rfl⟩
    have hint : ∀ e ∈ Eset, IsIntegral ℤ e := by
      intro e he
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 he
      rw [slpVal_eq_exprVal]
      exact isIntegral_exprVal hg.1 ℓ (E k).toMvPolynomial
    have hB1 : (1 : ℝ) ≤ 2 ^ V := one_le_pow₀ (by norm_num)
    have hEB : ∀ e ∈ Eset, ‖e‖ ≤ 2 ^ V := by
      intro e he
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 he
      exact hV k
    have hcard : Eset.card ≤ M :=
      (Finset.card_image_le.trans (by simp)).trans hfam_len
    have hsep := separation_of_card_le hcc hint hB1 hEB hcard
      (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
      (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩) hneE
    have hpow_eq : ((2 * (2 : ℝ) ^ V) ^ (M ^ 2)) = (2 : ℝ) ^ sepK := by
      rw [← pow_succ', ← pow_mul]
      congr 1
      simp only [sepK, sq]
    have hsep_pow : ((2 : ℝ) ^ sepK)⁻¹ ≤ ‖slpVal ℓ (E i) - slpVal ℓ (E j)‖ := by
      rwa [← hpow_eq]
    exact checkPairSepP_complete hO prec sepK (E i) (E j) (herr i) (herr j) hsep_pow
  let stepFn := fun acc p => (multilinearSepStepP f.natDegree d prec sepK c acc p).run O
  have hfold : ∀ (l : List (List (Fin d → Fin f.natDegree) × List (Fin d → Fin f.natDegree)))
      (done : List (List (Fin d → Fin f.natDegree) × List (Fin d → Fin f.natDegree)))
      (ws : List (ℤ × (Fin d → Fin f.natDegree))),
      (∀ p ∈ l, p ∈ pairs) →
      (∀ p ∈ done, p ∈ pairs) →
      done.length + l.length ≤ pairs.length →
      ws.length = done.length →
      (∀ q ∈ ws, q.1.natAbs ≤ pairs.length) →
      (∀ p ∈ done,
        slpVal ℓ (comboMultilinearSLP f.natDegree d ws p.1) ≠
          slpVal ℓ (comboMultilinearSLP f.natDegree d ws p.2)) →
      (l.foldl stepFn (some (done, ws))).isSome = true := by
    intro l
    induction l with
    | nil => intro done ws _ _ _ _ _ _; simp
    | cons p l ih =>
      intro done ws hl hd hlen hws_len hq hdone_sep
      rw [List.foldl_cons]
      have hp_in : p ∈ pairs := hl p List.mem_cons_self
      have hp_fam := hpairs_mem p hp_in
      have hnd_p : p.1.Nodup ∧ p.2.Nodup := ⟨hfam_nd p.1 hp_fam.1, hfam_nd p.2 hp_fam.2⟩
      have hne_p := hne p hp_in
      obtain ⟨e₀, he₀⟩ := multilinear_sep_exists (fun i => (ℓ i : ℂ)) hℓinj
        p.1.toFinset p.2.toFinset hne_p
      have hval_e0 : slpVal ℓ (multilinearSumSLP f.natDegree d e₀ p.1) ≠
          slpVal ℓ (multilinearSumSLP f.natDegree d e₀ p.2) := by
        change (multilinearSumSLP f.natDegree d e₀ p.1).eval (fun i => (ℓ i : ℂ)) ≠
          (multilinearSumSLP f.natDegree d e₀ p.2).eval (fun i => (ℓ i : ℂ))
        rw [eval_multilinearSumSLP_nodup e₀ hnd_p.1, eval_multilinearSumSLP_nodup e₀ hnd_p.2]
        exact he₀
      obtain ⟨i₀, hi₀⟩ := List.mem_iff_get.1 hp_fam.1
      obtain ⟨j₀, hj₀⟩ := List.mem_iff_get.1 hp_fam.2
      have hsep_e0 : (checkPairSepP prec sepK c (multilinearSumSLP f.natDegree d e₀ p.1)
          (multilinearSumSLP f.natDegree d e₀ p.2)).run O = true := by
        have hfam_e0 := hsep_fam (fun k => multilinearSumSLP f.natDegree d e₀ (fam.get k))
          (fun k => norm_eval_multilinearSumSLP_le e₀ (fam.get k) hMpos hMpos
            (hfam_le _ (List.get_mem _ _)) _ hroot)
          (fun k => evalApprox_err_of_multilinearSum hO hg d Mc Mc L prec sepK e₀ (fam.get k)
            (hfam_le _ (List.get_mem _ _)) le_rfl)
          (fun π hπ k => by
            obtain ⟨S', hS', hmap⟩ := hgal π hπ (fam.get k) (List.get_mem _ _)
            obtain ⟨k', hk'⟩ := List.mem_iff_get.1 hS'
            refine ⟨k', ?_⟩
            have h1 := slpVal_relabel_comboMultilinear_map (ℓ := ℓ) [(1, e₀)]
              (hfam_nd _ (List.get_mem _ _)) (hfam_nd _ hS') π hmap
            change ((comboMultilinearSLP f.natDegree d [(1, e₀)] (fam.get k)).relabel π).eval _ =
              (comboMultilinearSLP f.natDegree d [(1, e₀)] S').eval _ at h1
            change ((multilinearSumSLP f.natDegree d e₀ (fam.get k)).relabel π).eval
                (fun i => (ℓ i : ℂ)) =
              (multilinearSumSLP f.natDegree d e₀ (fam.get k')).eval (fun i => (ℓ i : ℂ))
            rw [hk', eval_relabel_eq, eval_multilinearSumSLP_nodup e₀ (hfam_nd _ (List.get_mem _ _)),
              eval_multilinearSumSLP_nodup e₀ (hfam_nd _ hS')]
            rw [eval_relabel_eq, eval_comboMultilinearSLP_nodup [(1, e₀)] (hfam_nd _ (List.get_mem _ _)),
              eval_comboMultilinearSLP_nodup [(1, e₀)] (hfam_nd _ hS')] at h1
            simpa using h1)
          i₀ j₀ (by
            have hi₀' : fam[i₀.1] = p.1 := hi₀
            have hj₀' : fam[j₀.1] = p.2 := hj₀
            change slpVal ℓ (multilinearSumSLP f.natDegree d e₀ fam[i₀.1]) ≠
              slpVal ℓ (multilinearSumSLP f.natDegree d e₀ fam[j₀.1])
            rw [hi₀', hj₀']
            exact hval_e0)
        have hi₀' : fam[i₀.1] = p.1 := hi₀
        have hj₀' : fam[j₀.1] = p.2 := hj₀
        change (checkPairSepP prec sepK c (multilinearSumSLP f.natDegree d e₀ fam[i₀.1])
          (multilinearSumSLP f.natDegree d e₀ fam[j₀.1])).run O = true at hfam_e0
        rwa [hi₀', hj₀'] at hfam_e0
      have hfind_e : ((findSepExpFromApproxP f.natDegree d prec sepK c p.1 p.2).run O).isSome = true :=
        findSepExpFromApproxP_complete f.natDegree d prec sepK c p.1 p.2 ⟨e₀, hsep_e0⟩
      cases hme : (findSepExpFromApproxP f.natDegree d prec sepK c p.1 p.2).run O with
      | none => simp [hme] at hfind_e
      | some e =>
        have he_chk := findSepExpFromApproxP_sound f.natDegree d prec sepK c p.1 p.2 e hme
        have hLp := maxPairLen_spec pairs p hp_in
        have he_sep : slpVal ℓ (multilinearSumSLP f.natDegree d e p.1) ≠
            slpVal ℓ (multilinearSumSLP f.natDegree d e p.2) :=
          checkPairSepP_sound hO prec sepK _ _
            (evalApprox_err_of_multilinearSum hO hg d Mc Mc L prec sepK e p.1 hLp.1 le_rfl)
            (evalApprox_err_of_multilinearSum hO hg d Mc Mc L prec sepK e p.2 hLp.2 le_rfl)
            he_chk
        let targets := done ++ [p]
        have htargets_in : ∀ q ∈ targets, q ∈ pairs := fun q hq0 => by
          rcases List.mem_append.1 hq0 with hq0 | hq0
          · exact hd q hq0
          · simp only [List.mem_singleton] at hq0; subst hq0; exact hp_in
        have hpig : ∃ k ∈ Finset.range (targets.length + 1), ∀ q ∈ targets,
            slpVal ℓ (comboMultilinearSLP f.natDegree d (ws ++ [(Int.ofNat k, e)]) q.1) ≠
              slpVal ℓ (comboMultilinearSLP f.natDegree d (ws ++ [(Int.ofNat k, e)]) q.2) := by
          have heval_append : ∀ (S : List (Fin d → Fin f.natDegree)) (k : ℕ),
              slpVal ℓ (comboMultilinearSLP f.natDegree d (ws ++ [(Int.ofNat k, e)]) S) =
                slpVal ℓ (comboMultilinearSLP f.natDegree d ws S) +
                  (k : ℂ) * slpVal ℓ (multilinearSumSLP f.natDegree d e S) := by
            intro S k
            change (comboMultilinearSLP f.natDegree d (ws ++ [(Int.ofNat k, e)]) S).eval _ =
              (comboMultilinearSLP f.natDegree d ws S).eval _ +
                (k : ℂ) * (multilinearSumSLP f.natDegree d e S).eval _
            simp only [eval_comboMultilinearSLP, eval_multilinearSumSLP, List.map_append,
              List.sum_append, List.map_singleton, List.sum_singleton]
            simp
          let bad : (List (Fin d → Fin f.natDegree) × List (Fin d → Fin f.natDegree)) → Finset ℕ :=
            fun q => (Finset.range (targets.length + 1)).filter fun k =>
              slpVal ℓ (comboMultilinearSLP f.natDegree d ws q.1) -
                slpVal ℓ (comboMultilinearSLP f.natDegree d ws q.2) +
                (k : ℂ) * (slpVal ℓ (multilinearSumSLP f.natDegree d e q.1) -
                  slpVal ℓ (multilinearSumSLP f.natDegree d e q.2)) = 0
          have hbad_card : ∀ q ∈ targets, (bad q).card ≤ 1 := by
            intro q hq0
            rw [Finset.card_le_one]
            intro k₁ hk₁ k₂ hk₂
            simp only [bad, Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
            have hq_nz : slpVal ℓ (comboMultilinearSLP f.natDegree d ws q.1) -
                  slpVal ℓ (comboMultilinearSLP f.natDegree d ws q.2) ≠ 0 ∨
                slpVal ℓ (multilinearSumSLP f.natDegree d e q.1) -
                  slpVal ℓ (multilinearSumSLP f.natDegree d e q.2) ≠ 0 := by
              rcases List.mem_append.1 hq0 with hq0 | hq0
              · exact Or.inl (sub_ne_zero.2 (hdone_sep q hq0))
              · simp only [List.mem_singleton] at hq0; subst hq0
                exact Or.inr (sub_ne_zero.2 he_sep)
            by_contra hkne
            have hsub0 : ((k₁ : ℂ) - (k₂ : ℂ)) *
                (slpVal ℓ (multilinearSumSLP f.natDegree d e q.1) -
                  slpVal ℓ (multilinearSumSLP f.natDegree d e q.2)) = 0 := by
              linear_combination hk₁.2 - hk₂.2
            have hk_ne : ((k₁ : ℂ) - (k₂ : ℂ)) ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne hkne)
            rcases mul_eq_zero.1 hsub0 with hkz | hb0
            · exact hk_ne hkz
            · rcases hq_nz with ha0 | hb_nz
              · rw [hb0, mul_zero, add_zero] at hk₁
                exact ha0 hk₁.2
              · exact hb_nz hb0
          let allBad : Finset ℕ := targets.toFinset.biUnion bad
          have hallBad_card : allBad.card < (Finset.range (targets.length + 1)).card := by
            calc allBad.card ≤ ∑ q ∈ targets.toFinset, (bad q).card := Finset.card_biUnion_le
              _ ≤ ∑ _q ∈ targets.toFinset, 1 := Finset.sum_le_sum fun q hq0 =>
                    hbad_card q (List.mem_toFinset.1 hq0)
              _ = targets.toFinset.card := by simp
              _ ≤ targets.length := List.toFinset_card_le targets
              _ < (Finset.range (targets.length + 1)).card := by simp
          obtain ⟨k, hk_range, hk_not_bad⟩ :=
            Finset.exists_mem_notMem_of_card_lt_card hallBad_card
          refine ⟨k, hk_range, fun q hq0 => ?_⟩
          have hk_nb : k ∉ bad q := fun hmem =>
            hk_not_bad (Finset.mem_biUnion.2 ⟨q, List.mem_toFinset.2 hq0, hmem⟩)
          simp only [bad, Finset.mem_filter, hk_range, true_and] at hk_nb
          rw [sub_ne_zero.symm]
          have hdiff : slpVal ℓ (comboMultilinearSLP f.natDegree d (ws ++ [(Int.ofNat k, e)]) q.1) -
                slpVal ℓ (comboMultilinearSLP f.natDegree d (ws ++ [(Int.ofNat k, e)]) q.2) =
              slpVal ℓ (comboMultilinearSLP f.natDegree d ws q.1) -
                slpVal ℓ (comboMultilinearSLP f.natDegree d ws q.2) +
                (k : ℂ) * (slpVal ℓ (multilinearSumSLP f.natDegree d e q.1) -
                  slpVal ℓ (multilinearSumSLP f.natDegree d e q.2)) := by
            rw [heval_append, heval_append]; ring
          rwa [hdiff]
        obtain ⟨k₀, hk₀_mem, hk₀_sep⟩ := hpig
        have hk₀_le : k₀ ≤ pairs.length := by
          rw [Finset.mem_range] at hk₀_mem
          have htlen : targets.length = done.length + 1 := by simp [targets]
          simp only [List.length_cons] at hlen
          omega
        have hchk_all : (checkWeightAllP f.natDegree d prec sepK c targets
            (ws ++ [(Int.ofNat k₀, e)])).run O = true := by
          rw [checkWeightAllP_iff]
          intro q hq0
          have hqin := htargets_in q hq0
          have hq_fam := hpairs_mem q hqin
          have hws_len' : (ws ++ [(Int.ofNat k₀, e)]).length ≤ Mc := by
            simp only [List.length_append, List.length_singleton, hws_len]
            simp only [List.length_cons] at hlen
            exact le_trans (by omega) (le_max_right 1 pairs.length)
          have hW' : ∀ r ∈ ws ++ [(Int.ofNat k₀, e)], r.1.natAbs ≤ Mc := by
            intro r hr
            rcases List.mem_append.1 hr with hr | hr
            · exact (hq r hr).trans (le_max_right _ _)
            · simp only [List.mem_singleton] at hr; subst hr
              change k₀ ≤ Mc
              exact hk₀_le.trans (le_max_right _ _)
          obtain ⟨iq, hiq⟩ := List.mem_iff_get.1 hq_fam.1
          obtain ⟨jq, hjq⟩ := List.mem_iff_get.1 hq_fam.2
          have hfam_q := hsep_fam
            (fun k => comboMultilinearSLP f.natDegree d (ws ++ [(Int.ofNat k₀, e)]) (fam.get k))
            (fun k => norm_eval_comboMultilinearSLP_le _ (fam.get k) hws_len' hW'
              (hfam_le _ (List.get_mem _ _)) _ hroot)
            (fun k => evalApprox_err_of_combo hO hg d Mc Mc L prec sepK _ (fam.get k)
              hws_len' hW' (hfam_le _ (List.get_mem _ _)) le_rfl)
            (fun π hπ k => by
              obtain ⟨S', hS', hmap⟩ := hgal π hπ (fam.get k) (List.get_mem _ _)
              obtain ⟨k', hk'⟩ := List.mem_iff_get.1 hS'
              refine ⟨k', ?_⟩
              rw [hk']
              exact slpVal_relabel_comboMultilinear_map _ (hfam_nd _ (List.get_mem _ _))
                (hfam_nd _ hS') π hmap)
            iq jq (by
              have hiq' : fam[iq.1] = q.1 := hiq
              have hjq' : fam[jq.1] = q.2 := hjq
              change slpVal ℓ (comboMultilinearSLP f.natDegree d (ws ++ [(Int.ofNat k₀, e)]) fam[iq.1]) ≠
                slpVal ℓ (comboMultilinearSLP f.natDegree d (ws ++ [(Int.ofNat k₀, e)]) fam[jq.1])
              rw [hiq', hjq']
              exact hk₀_sep q hq0)
          have hiq' : fam[iq.1] = q.1 := hiq
          have hjq' : fam[jq.1] = q.2 := hjq
          change (checkPairSepP prec sepK c
            (comboMultilinearSLP f.natDegree d (ws ++ [(Int.ofNat k₀, e)]) fam[iq.1])
            (comboMultilinearSLP f.natDegree d (ws ++ [(Int.ofNat k₀, e)]) fam[jq.1])).run O = true at hfam_q
          rwa [hiq', hjq'] at hfam_q
        have hfind_lam : ((findGreedyWeightFromApproxP f.natDegree d prec sepK c targets ws e).run O).isSome =
            true :=
          findGreedyWeightFromApproxP_complete f.natDegree d prec sepK c targets ws e
            ⟨Int.ofNat k₀, List.mem_map.2 ⟨k₀, List.mem_range.2 (Finset.mem_range.1 hk₀_mem), rfl⟩, hchk_all⟩
        cases hml : (findGreedyWeightFromApproxP f.natDegree d prec sepK c targets ws e).run O with
        | none => simp [hml] at hfind_lam
        | some lam =>
          obtain ⟨hmem_lam, hchk_lam⟩ := findGreedyWeightFromApproxP_sound f.natDegree d prec sepK c
            targets ws e lam hml
          have hlam_le : lam.natAbs ≤ pairs.length := by
            simp only [List.mem_map, List.mem_range] at hmem_lam
            obtain ⟨k, hk, rfl⟩ := hmem_lam
            have htlen : targets.length = done.length + 1 := by simp [targets]
            simp only [List.length_cons] at hlen
            change k ≤ pairs.length
            omega
          have hstep_eq : stepFn (some (done, ws)) p = some (targets, ws ++ [(lam, e)]) := by
            simp only [stepFn, multilinearSepStepP, Prog.run_bind, hme]
            rw [hml]
            rfl
          rw [hstep_eq]
          refine ih targets (ws ++ [(lam, e)]) (fun r hr => hl r (List.mem_cons_of_mem _ hr))
            htargets_in (by simp [targets]; simp only [List.length_cons] at hlen; omega)
            (by simp [targets, hws_len]) ?_ ?_
          · intro r hr
            rcases List.mem_append.1 hr with hr | hr
            · exact hq r hr
            · simp only [List.mem_singleton] at hr; subst hr; exact hlam_le
          · intro q hq0
            have hqin := htargets_in q hq0
            have hLq := maxPairLen_spec pairs q hqin
            have hws_len'' : (ws ++ [(lam, e)]).length ≤ Mc := by
              simp only [List.length_append, List.length_singleton, hws_len]
              simp only [List.length_cons] at hlen
              exact le_trans (by omega) (le_max_right 1 pairs.length)
            have hW'' : ∀ r ∈ ws ++ [(lam, e)], r.1.natAbs ≤ Mc := by
              intro r hr
              rcases List.mem_append.1 hr with hr | hr
              · exact (hq r hr).trans (le_max_right _ _)
              · simp only [List.mem_singleton] at hr; subst hr; exact hlam_le.trans (le_max_right _ _)
            exact checkPairSepP_sound hO prec sepK _ _
              (evalApprox_err_of_combo hO hg d Mc Mc L prec sepK _ q.1 hws_len'' hW'' hLq.1 le_rfl)
              (evalApprox_err_of_combo hO hg d Mc Mc L prec sepK _ q.2 hws_len'' hW'' hLq.2 le_rfl)
              (hchk_lam q hq0)
  have hsome : ((multilinearSepFamilyP f a d M pairs).run O).isSome = true := by
    simp only [multilinearSepFamilyP, multilinearSepWithPrecP, multilinearSepFromApproxP,
      Prog.run_bind, Prog.run_pure', run_foldlM]
    have h1 := hfold pairs [] [] (fun _ hp => hp) (fun _ hp => absurd hp List.not_mem_nil)
      (by simp) rfl (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
    cases hfl : pairs.foldl stepFn (some ([], [])) with
    | none => simp [hfl] at h1
    | some _ => simp
  cases hres : (multilinearSepFamilyP f a d M pairs).run O with
  | none => simp [hres] at hsome
  | some ws =>
    obtain ⟨h1, h2, h3⟩ := multilinearSepFamilyP_sound hO hg d M pairs ws hres
    exact ⟨ws, rfl, h1, h2, h3⟩

theorem cost_checkPairSepP_le {O : GOracle} {K₀ n : ℕ} (hO : Level0Spec O)
    (hK₀ : ∀ q, O.cost q ≤ K₀ * (q.size + 2) ^ K₀)
    (prec sepK S D W : ℕ) (c : List (ℚ × ℚ)) (hcW : ∀ i, approxSize (c.getD i (0, 0)) ≤ W)
    (E₁ E₂ : SLP n) (hS₁ : E₁.size ≤ S) (hD₁ : E₁.deg ≤ D) (hS₂ : E₂.size ≤ S) (hD₂ : E₂.deg ≤ D) :
    (checkPairSepP prec sepK c E₁ E₂).cost O ≤
      (2 * S + 1) * (K₀ * 3 ^ K₀) +
        6 * (K₀ * (16 * (2 * ((S + D + W + 2) * (S + D) + 2 * prec + 4) + 6) + 6) ^ K₀) := by
  simp only [checkPairSepP, Prog.cost_bind, run_distSqP hO, run_qleP hO]
  set v₁ := E₁.evalApprox prec fun i => c.getD i (0, 0)
  set v₂ := E₂.evalApprox prec fun i => c.getD i (0, 0)
  have hst : (stepsLinP (E₁.size + E₂.size + 1)).cost O ≤ (2 * S + 1) * (K₀ * 3 ^ K₀) :=
    (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ (by omega))
  set AV : ℕ := 2 * ((S + D + W + 2) * (S + D) + 2 * prec + 4) + 6
  have hD0 : 0 < 2 ^ prec := by positivity
  have hv₁ : approxSize v₁ ≤ AV := by
    have hs := cSmall_evalApprox E₁ prec (fun i => c.getD i (0, 0)) (fun i => hcW i.1)
      (hS₁.trans (Nat.le_add_right S D)) (hD₁.trans (Nat.le_add_left D S))
    have h1 := ratSize_le_of_small hD0 (le_refl (2 ^ prec)) hs.1
    have h2 := ratSize_le_of_small hD0 (le_refl (2 ^ prec)) hs.2
    show approxSize v₁ ≤ AV
    unfold approxSize; dsimp only [v₁, AV]; omega
  have hv₂ : approxSize v₂ ≤ AV := by
    have hs := cSmall_evalApprox E₂ prec (fun i => c.getD i (0, 0)) (fun i => hcW i.1)
      (hS₂.trans (Nat.le_add_right S D)) (hD₂.trans (Nat.le_add_left D S))
    have h1 := ratSize_le_of_small hD0 (le_refl (2 ^ prec)) hs.1
    have h2 := ratSize_le_of_small hD0 (le_refl (2 ^ prec)) hs.2
    show approxSize v₂ ≤ AV
    unfold approxSize; dsimp only [v₂, AV]; omega
  have hdsq : (distSqP v₁ v₂).cost O ≤ 5 * (K₀ * (16 * AV + 6) ^ K₀) := by
    refine (cost_le_of_allQ_size O hK₀ _ (S := 16 * AV + 4)
      (allQ_mono O (P' := fun q => q.size ≤ 16 * AV + 4) (fun q hq => by omega) _
        (allQ_distSqP hO v₁ v₂))).trans ?_
    rw [queries_distSqP]
  have hqle : (qleP (distSq v₁ v₂) 0).cost O ≤ 1 * (K₀ * (16 * AV + 6) ^ K₀) := by
    change O.cost (.prim (.qle (distSq v₁ v₂) 0)) + 0 ≤ _
    rw [add_zero, one_mul]
    refine (hK₀ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    simp only [Query.size, PrimOp.size]
    have h1 := ratSize_distSq_le v₁ v₂
    have h0 : ratSize (0 : ℚ) = 3 := by simp [ratSize, bitLen]
    omega
  have htail : (if decide (distSq v₁ v₂ ≤ 0) = true then (pure false : GProg Bool)
      else pure (gtTwoNegPow (distSq v₁ v₂) (2 * (sepK + 1)))).cost O = 0 := by
    split_ifs <;> rfl
  rw [htail]
  omega

theorem cost_multilinearSepWithBound_polyB {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {M_fn : ℕ → ℕ} (hM_fn : PolyB M_fn) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (d M sepK : ℕ)
      (pairs : List (List (Fin d → Fin f.natDegree) × List (Fin d → Fin f.natDegree))),
      let Mc := max 1 pairs.length
      let L := maxPairLen pairs
      let V := comboValExp f.natDegree d Mc Mc L (polySize f)
      let E := comboErrExp f.natDegree d Mc Mc L (polySize f)
      let X := inSize f a + f.natDegree ^ d + pairs.length + maxPairLen pairs + d + M
      sepK ≤ (V + 2) * M_fn X →
      (multilinearSepWithPrecP f a d (sepK + 3 + E) sepK pairs).cost O ≤
        K * (X + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨K₁, hK₁⟩ := labApprox_cost hO hA
  obtain ⟨KA, hKA⟩ := hA
  let SB : ℕ → ℕ := fun X => (X + 1) * (X * (X * (2 * X + 4) + 5) + (X + 2) + 7) + 2
  let DB : ℕ → ℕ := fun X => X * (X + 1) + X + (X + 1) + 4
  let VB : ℕ → ℕ := fun X => 3 * X + 2 + X * X * X
  let EB : ℕ → ℕ := fun X => (4 * X + 2) * (2 + (X + 2) * DB X) + 1
  let KB : ℕ → ℕ := fun X => (VB X + 2) * M_fn X
  let PB : ℕ → ℕ := fun X => KB X + 3 + EB X
  let E' : ℕ → ℕ := fun X => (X + PB X) + matchExp (X + PB X) (X + PB X + 2) + 2
  let WB : ℕ → ℕ := fun X => KA * (X + E' X + 2) ^ KA + 12
  let AV : ℕ → ℕ := fun X => 2 * ((SB X + DB X + WB X + 2) * (SB X + DB X) + 2 * PB X + 4) + 6
  let C₀ : ℕ → ℕ := fun X =>
    (2 * SB X + 1) * (K₀ * 3 ^ K₀) + 6 * (K₀ * (16 * AV X + 6) ^ K₀)
  let G : ℕ → ℕ := fun X =>
    K₁ * (X + PB X + 2) ^ K₁ + X * (X * C₀ X + (X + 1) * (X * C₀ X))
  have hSB : PolyB SB := polyB_add (polyB_mul (polyB_add polyB_id (polyB_const 1))
    (polyB_add (polyB_add (polyB_mul polyB_id (polyB_add (polyB_mul polyB_id (polyB_add
      (polyB_mul (polyB_const 2) polyB_id) (polyB_const 4))) (polyB_const 5)))
      (polyB_add polyB_id (polyB_const 2))) (polyB_const 7))) (polyB_const 2)
  have hDB : PolyB DB := polyB_add (polyB_add (polyB_add (polyB_mul polyB_id
    (polyB_add polyB_id (polyB_const 1))) polyB_id) (polyB_add polyB_id (polyB_const 1)))
    (polyB_const 4)
  have hVB : PolyB VB := polyB_add (polyB_add (polyB_mul (polyB_const 3) polyB_id)
    (polyB_const 2)) (polyB_mul (polyB_mul polyB_id polyB_id) polyB_id)
  have hEB : PolyB EB := polyB_add (polyB_mul (polyB_add (polyB_mul (polyB_const 4) polyB_id)
    (polyB_const 2)) (polyB_add (polyB_const 2) (polyB_mul (polyB_add polyB_id (polyB_const 2))
      hDB))) (polyB_const 1)
  have hKB : PolyB KB := polyB_mul (polyB_add hVB (polyB_const 2)) hM_fn
  have hPB : PolyB PB := polyB_add (polyB_add hKB (polyB_const 3)) hEB
  have hXP : PolyB fun X => X + PB X := polyB_add polyB_id hPB
  have hE' : PolyB E' := polyB_add (polyB_add hXP (polyB_comp (h := fun Y => matchExp Y (Y + 2))
    (g := fun X => X + PB X) polyB_matchExp hXP)) (polyB_const 2)
  have hWB : PolyB WB := polyB_add (polyB_mul (polyB_const KA)
    (polyB_pow (polyB_add (polyB_add polyB_id hE') (polyB_const 2)) KA)) (polyB_const 12)
  have hAV : PolyB AV := polyB_add (polyB_mul (polyB_const 2) (polyB_add (polyB_add
    (polyB_mul (polyB_add (polyB_add (polyB_add hSB hDB) hWB) (polyB_const 2)) (polyB_add hSB hDB))
    (polyB_mul (polyB_const 2) hPB)) (polyB_const 4))) (polyB_const 6)
  have hC₀ : PolyB C₀ := polyB_add
    (polyB_mul (polyB_add (polyB_mul (polyB_const 2) hSB) (polyB_const 1))
      (polyB_const (K₀ * 3 ^ K₀)))
    (polyB_mul (polyB_const 6) (polyB_mul (polyB_const K₀) (polyB_pow
      (polyB_add (polyB_mul (polyB_const 16) hAV) (polyB_const 6)) K₀)))
  have hG : PolyB G := polyB_add (polyB_mul (polyB_const K₁)
    (polyB_pow (polyB_add hXP (polyB_const 2)) K₁))
    (polyB_mul polyB_id (polyB_add (polyB_mul polyB_id hC₀)
      (polyB_mul (polyB_add polyB_id (polyB_const 1)) (polyB_mul polyB_id hC₀))))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a d M sepK pairs hsepK_ub => le_trans ?_ (hK _)⟩
  set X := inSize f a + f.natDegree ^ d + pairs.length + maxPairLen pairs + d + M
  have hin : inSize f a ≤ X := by omega
  have hps : polySize f ≤ X := by unfold inSize at hin; omega
  have hndeg : f.natDegree ≤ X := (natDegree_le_polySize f).trans hps
  have hnd : f.natDegree ^ d ≤ X := by omega
  have hM : pairs.length ≤ X := by omega
  have hL : maxPairLen pairs ≤ X := by omega
  have hd : d ≤ X := by omega
  set Mc := max 1 pairs.length
  set L := maxPairLen pairs
  set V := comboValExp f.natDegree d Mc Mc L (polySize f)
  set E := comboErrExp f.natDegree d Mc Mc L (polySize f)
  set prec := sepK + 3 + E
  have hMc_le : Mc ≤ X + 1 := by simp only [Mc]; omega
  have hVle : V ≤ VB X := by
    unfold V comboValExp
    have hszM : Nat.size Mc ≤ Mc := Nat.size_le.2 Nat.lt_two_pow_self
    have hszL : Nat.size L ≤ L := Nat.size_le.2 Nat.lt_two_pow_self
    have hmul : polySize f * d * (f.natDegree - 1) ≤ X * X * X := by
      have hn1 : f.natDegree - 1 ≤ X := by omega
      gcongr
    simp only [VB]
    omega
  have hEle : E ≤ EB X := by
    unfold E comboErrExp
    dsimp only
    have hbitM : bitLen (Mc : ℤ) ≤ X + 2 := (bitLen_le_natAbs_add_one (Mc : ℤ)).trans (by simp; omega)
    have hcExp : max (polySize f + 1) (max 2 (bitLen (Mc : ℤ))) ≤ X + 2 := by omega
    have hdegB : d * (f.natDegree + 1) + L + Mc + 4 ≤ DB X := by
      simp only [DB]
      have hmul : d * (f.natDegree + 1) ≤ X * (X + 1) := by gcongr
      omega
    have hdepthB : Mc + L + d + f.natDegree + 1 ≤ 4 * X + 2 := by omega
    simp only [EB]
    gcongr
  have hsepK : sepK ≤ KB X := by
    refine hsepK_ub.trans ?_
    simp only [KB]
    gcongr
  have hprec : prec ≤ PB X := by
    simp only [prec, PB]
    omega
  set c := (labApproxP f a prec).run O
  have hP' : matchPrec f a prec ≤ E' X := by
    have h1 := matchPrec_le f a prec
    have h2 := matchExp_mono (n := inSize f a + prec) (n' := X + PB X)
      (T := inSize f a + prec + 2) (T' := X + PB X + 2) (by omega) (by omega)
    simp only [E']; omega
  have hcw : ∀ w ∈ c, approxSize w ≤ KA * (X + E' X + 2) ^ KA + 6 := by
    intro w hw
    rcases labApprox_mem hO hw with hw | rfl
    · have h1 : approxSize w ≤ approxListSize (ansRoots O f (matchPrec f a prec)) :=
        approxSize_le_of_mem hw
      have h2 := hKA (.approxRoots f (matchPrec f a prec))
      change approxListSize (ansRoots O f (matchPrec f a prec)) ≤
        KA * (polySize f + matchPrec f a prec + 2) ^ KA at h2
      have h3 : KA * (polySize f + matchPrec f a prec + 2) ^ KA ≤ KA * (X + E' X + 2) ^ KA :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      omega
    · rw [approxSize_zero]; omega
  have hcW : ∀ i, approxSize (c.getD i (0, 0)) ≤ WB X := fun i =>
    (approxSize_getD_le hcw i).trans (by simp only [WB]; omega)
  have hcheck : ∀ E₁ E₂ : SLP f.natDegree,
      E₁.size ≤ SB X → E₁.deg ≤ DB X → E₂.size ≤ SB X → E₂.deg ≤ DB X →
      (checkPairSepP prec sepK c E₁ E₂).cost O ≤ C₀ X := by
    intro E₁ E₂ hs1 hd1 hs2 hd2
    refine (cost_checkPairSepP_le hO hK₀ prec sepK (SB X) (DB X) (WB X) c hcW E₁ E₂ hs1 hd1 hs2 hd2).trans ?_
    simp only [C₀, AV]
    gcongr
  have hmult_sd : ∀ (e : Fin d → Fin f.natDegree) (S : List (Fin d → Fin f.natDegree)),
      S.length ≤ maxPairLen pairs →
      (multilinearSumSLP f.natDegree d e S).size ≤ SB X ∧
        (multilinearSumSLP f.natDegree d e S).deg ≤ DB X := by
    intro e S hSL
    unfold multilinearSumSLP multilinearSumE
    constructor
    · rw [SExpr.size_toSLP, SExpr.nodes_sumE, SExpr.cbits_sumE]
      have hn := SExpr.sum_map_le (S.map (monomTupleE f.natDegree d e))
        (fun (y : SExpr f.natDegree) => y.nodes + 1) (d * (2 * f.natDegree + 2) + 2)
        fun y hy => by
          obtain ⟨u, -, rfl⟩ := List.mem_map.1 hy
          have := nodes_monomTupleE_le e u; omega
      have hc := SExpr.sum_map_le (S.map (monomTupleE f.natDegree d e)) SExpr.cbits (2 * d + 2)
        fun y hy => by
          obtain ⟨u, -, rfl⟩ := List.mem_map.1 hy; exact cbits_monomTupleE_le e u
      rw [List.length_map] at hn hc
      simp only [SB]
      have hsum : S.length * (d * (2 * f.natDegree + 2) + 2) + 1 + (S.length * (2 * d + 2) + 1) ≤
          1 * (X * (X * (2 * X + 4) + 5) + (X + 2) + 7) + 2 := by
        have h1 : S.length * (d * (2 * f.natDegree + 2) + 2) + S.length * (2 * d + 2) =
            S.length * (d * (2 * f.natDegree + 4) + 4) := by ring
        have h2 : S.length * (d * (2 * f.natDegree + 4) + 4) ≤ X * (X * (2 * X + 4) + 5) := by
          have : S.length ≤ X := hSL.trans hL
          gcongr; omega
        omega
      have hmul : 1 * (X * (X * (2 * X + 4) + 5) + (X + 2) + 7) ≤
          (X + 1) * (X * (X * (2 * X + 4) + 5) + (X + 2) + 7) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · refine (SExpr.deg_toSLP_le _).trans ?_
      have hsm := SExpr.tdeg_sumE_le (S.map (monomTupleE f.natDegree d e))
        (d * (f.natDegree + 1) + 1) fun y hy => by
          obtain ⟨u, -, rfl⟩ := List.mem_map.1 hy; exact tdeg_monomTupleE_le e u
      rw [List.length_map] at hsm
      simp only [DB]
      have hmul : d * (f.natDegree + 1) ≤ X * (X + 1) := by gcongr
      have := hSL.trans hL
      omega
  have hcombo_sd : ∀ (ws : List (ℤ × (Fin d → Fin f.natDegree)))
      (S : List (Fin d → Fin f.natDegree)),
      ws.length ≤ pairs.length + 1 → (∀ r ∈ ws, r.1.natAbs ≤ pairs.length + 2) →
      S.length ≤ maxPairLen pairs →
      (comboMultilinearSLP f.natDegree d ws S).size ≤ SB X ∧
        (comboMultilinearSLP f.natDegree d ws S).deg ≤ DB X := by
    intro ws S hwlen hW hSL
    constructor
    · refine (size_comboMultilinearSLP_le ws S (pairs.length + 2) hW).trans ?_
      simp only [SB]
      have h1 : ws.length ≤ X + 1 := hwlen.trans (by omega)
      have h2 : S.length ≤ X := hSL.trans hL
      gcongr
    · refine (deg_comboMultilinearSLP_le ws S).trans ?_
      simp only [DB]
      have h1 : ws.length ≤ X + 1 := hwlen.trans (by omega)
      have h2 : S.length ≤ X := hSL.trans hL
      gcongr
  -- Bound cost of findSepExpFromApproxP, checkWeightAllP, findGreedyWeightFromApproxP, and foldl
  have hc_findSep : ∀ S₁ S₂ : List (Fin d → Fin f.natDegree),
      S₁.length ≤ maxPairLen pairs → S₂.length ≤ maxPairLen pairs →
      (findSepExpFromApproxP f.natDegree d prec sepK c S₁ S₂).cost O ≤ X * C₀ X := by
    intro S₁ S₂ h1 h2
    unfold findSepExpFromApproxP
    refine (Prog.cost_foldlM_le (c := C₀ X) (β := Option (Fin d → Fin f.natDegree)) O _
      (tupleExpList d f.natDegree) none fun acc e _ => ?_).trans ?_
    · cases acc with
      | some _ => simp
      | none =>
        simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
        have hs1 := hmult_sd e S₁ h1
        have hs2 := hmult_sd e S₂ h2
        exact hcheck _ _ hs1.1 hs1.2 hs2.1 hs2.2
    · rw [length_tupleExpList]
      exact Nat.mul_le_mul_right _ hnd
  have hc_chkAll : ∀ (targets : List (List (Fin d → Fin f.natDegree) × List (Fin d → Fin f.natDegree)))
      (ws : List (ℤ × (Fin d → Fin f.natDegree))),
      targets.length ≤ pairs.length → (∀ q ∈ targets, q ∈ pairs) →
      ws.length ≤ pairs.length + 1 → (∀ r ∈ ws, r.1.natAbs ≤ pairs.length + 2) →
      (checkWeightAllP f.natDegree d prec sepK c targets ws).cost O ≤ X * C₀ X := by
    intro targets ws htlen htin hwlen hW
    unfold checkWeightAllP
    refine (Prog.cost_foldlM_le (c := C₀ X) (β := Bool) O _ targets true fun acc q hq => ?_).trans ?_
    · cases acc
      · simp
      · simp only [↓reduceIte]
        have hLq := maxPairLen_spec pairs q (htin q hq)
        have hc1 := hcombo_sd ws q.1 hwlen hW hLq.1
        have hc2 := hcombo_sd ws q.2 hwlen hW hLq.2
        exact hcheck _ _ hc1.1 hc1.2 hc2.1 hc2.2
    · exact Nat.mul_le_mul_right _ (htlen.trans hM)
  have hc_findW : ∀ (targets : List (List (Fin d → Fin f.natDegree) × List (Fin d → Fin f.natDegree)))
      (ws : List (ℤ × (Fin d → Fin f.natDegree))) (e : Fin d → Fin f.natDegree),
      targets.length ≤ pairs.length → (∀ q ∈ targets, q ∈ pairs) →
      ws.length ≤ pairs.length → (∀ r ∈ ws, r.1.natAbs ≤ pairs.length + 2) →
      (findGreedyWeightFromApproxP f.natDegree d prec sepK c targets ws e).cost O ≤
        (X + 1) * (X * C₀ X) := by
    intro targets ws e htlen htin hwlen hW
    unfold findGreedyWeightFromApproxP
    refine (Prog.cost_foldlM_le (c := X * C₀ X) (β := Option ℤ) O _ _ none fun acc lam hlam => ?_).trans ?_
    · cases acc with
      | some _ => simp
      | none =>
        simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
        have hlam_le : lam.natAbs ≤ pairs.length + 2 := by
          simp only [List.mem_map, List.mem_range] at hlam
          obtain ⟨k, hk, rfl⟩ := hlam
          change k ≤ pairs.length + 2
          omega
        refine hc_chkAll targets (ws ++ [(lam, e)]) htlen htin
          (by simp only [List.length_append, List.length_singleton]; omega) fun r hr => ?_
        rcases List.mem_append.1 hr with hr | hr
        · exact hW r hr
        · simp only [List.mem_singleton] at hr; subst hr; exact hlam_le
    · simp only [List.length_map, List.length_range]
      exact Nat.mul_le_mul_right _ (by omega)
  have hc_approx : (labApproxP f a prec).cost O ≤ K₁ * (X + PB X + 2) ^ K₁ :=
    (hK₁ f a prec).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hfold_cost : ∀ (l : List (List (Fin d → Fin f.natDegree) × List (Fin d → Fin f.natDegree)))
      (acc : Option (List (List (Fin d → Fin f.natDegree) × List (Fin d → Fin f.natDegree)) ×
        List (ℤ × (Fin d → Fin f.natDegree)))),
      (∀ q ∈ l, q ∈ pairs) →
      (match acc with
        | none => True
        | some (done, ws) => done.length + l.length ≤ pairs.length ∧
            (∀ q ∈ done, q ∈ pairs) ∧ ws.length ≤ done.length ∧
            (∀ r ∈ ws, r.1.natAbs ≤ pairs.length + 2)) →
      (l.foldlM (multilinearSepStepP f.natDegree d prec sepK c) acc).cost O ≤
        l.length * (X * C₀ X + (X + 1) * (X * C₀ X)) := by
    intro l
    induction l with
    | nil => intro acc _ _; simp
    | cons p l ih =>
      intro acc hl hacc
      rw [List.foldlM_cons, Prog.cost_bind, List.length_cons, Nat.succ_mul]
      have hp_in : p ∈ pairs := hl p List.mem_cons_self
      have hl' : ∀ q ∈ l, q ∈ pairs := fun q hq => hl q (List.mem_cons_of_mem _ hq)
      cases acc with
      | none =>
        have ih0 := ih none hl' trivial
        simp only [multilinearSepStepP, Prog.run_pure', Prog.cost_pure', zero_add] at ih0 ⊢
        omega
      | some pr =>
        rcases pr with ⟨done, ws⟩
        obtain ⟨hlen, hdin, hwlen, hW⟩ := hacc
        have hLp := maxPairLen_spec pairs p hp_in
        have hdlen : done.length + 1 ≤ pairs.length := by
          simp only [List.length_cons] at hlen; omega
        have hw_le : ws.length ≤ pairs.length := hwlen.trans (by omega)
        have htargets_len : (done ++ [p]).length ≤ pairs.length := by
          simp only [List.length_append, List.length_singleton]; exact hdlen
        have htargets_in : ∀ q ∈ done ++ [p], q ∈ pairs := fun q hq => by
          rcases List.mem_append.1 hq with hq | hq
          · exact hdin q hq
          · simp only [List.mem_singleton] at hq; subst hq; exact hp_in
        have hstep_c : (multilinearSepStepP f.natDegree d prec sepK c (some (done, ws)) p).cost O ≤
            X * C₀ X + (X + 1) * (X * C₀ X) := by
          simp only [multilinearSepStepP, Prog.cost_bind]
          have hc1 := hc_findSep p.1 p.2 hLp.1 hLp.2
          have hc2 : (match (findSepExpFromApproxP f.natDegree d prec sepK c p.1 p.2).run O with
            | none => (pure none : GProg _)
            | some e => do
              let mlam ← findGreedyWeightFromApproxP f.natDegree d prec sepK c (done ++ [p]) ws e
              match mlam with
              | none => pure none
              | some lam => pure (some (done ++ [p], ws ++ [(lam, e)]))).cost O ≤
              (X + 1) * (X * C₀ X) := by
            cases hme : (findSepExpFromApproxP f.natDegree d prec sepK c p.1 p.2).run O with
            | none => simp only [Prog.cost_pure']; exact Nat.zero_le _
            | some e =>
              dsimp only
              simp only [Prog.cost_bind]
              cases hml : (findGreedyWeightFromApproxP f.natDegree d prec sepK c
                  (done ++ [p]) ws e).run O with
              | none =>
                simp only [Prog.cost_pure']
                have hc2' := hc_findW (done ++ [p]) ws e htargets_len htargets_in hw_le hW
                omega
              | some lam =>
                simp only [Prog.cost_pure']
                have hc2' := hc_findW (done ++ [p]) ws e htargets_len htargets_in hw_le hW
                omega
          refine Nat.add_le_add hc1 ?_
          cases hme : (findSepExpFromApproxP f.natDegree d prec sepK c p.1 p.2).run O with
          | none => simp only [Prog.cost_pure']; exact Nat.zero_le _
          | some e =>
            dsimp only
            simp only [Prog.cost_bind]
            cases hml : (findGreedyWeightFromApproxP f.natDegree d prec sepK c
                (done ++ [p]) ws e).run O with
            | none =>
              simp only [Prog.cost_pure']
              have hc2' := hc_findW (done ++ [p]) ws e htargets_len htargets_in hw_le hW
              omega
            | some lam =>
              simp only [Prog.cost_pure']
              have hc2' := hc_findW (done ++ [p]) ws e htargets_len htargets_in hw_le hW
              omega
        have hnext_inv : match (multilinearSepStepP f.natDegree d prec sepK c (some (done, ws)) p).run O with
            | none => True
            | some (done', ws') => done'.length + l.length ≤ pairs.length ∧
                (∀ q ∈ done', q ∈ pairs) ∧ ws'.length ≤ done'.length ∧
                (∀ r ∈ ws', r.1.natAbs ≤ pairs.length + 2) := by
          simp only [multilinearSepStepP, Prog.run_bind]
          cases hme : (findSepExpFromApproxP f.natDegree d prec sepK c p.1 p.2).run O with
          | none => simp
          | some e =>
            dsimp only
            rw [Prog.run_bind]
            cases hml : (findGreedyWeightFromApproxP f.natDegree d prec sepK c
                (done ++ [p]) ws e).run O with
            | none =>
              dsimp only
              rw [Prog.run_pure']
              trivial
            | some lam =>
              dsimp only
              rw [Prog.run_pure']
              have hlam_le : lam.natAbs ≤ pairs.length + 2 := by
                have hmem := (findGreedyWeightFromApproxP_sound f.natDegree d prec sepK c
                  (done ++ [p]) ws e lam hml).1
                simp only [List.mem_map, List.mem_range] at hmem
                obtain ⟨k, hk, rfl⟩ := hmem
                simp only [List.length_append, List.length_singleton] at hk
                simp only [List.length_cons] at hlen
                change k ≤ pairs.length + 2
                omega
              refine ⟨?_, htargets_in, ?_, fun r hr => ?_⟩
              · simp only [List.length_append, List.length_singleton]
                simp only [List.length_cons] at hlen; omega
              · simp only [List.length_append, List.length_singleton]; omega
              · rcases List.mem_append.1 hr with hr | hr
                · exact hW r hr
                · simp only [List.mem_singleton] at hr; subst hr; exact hlam_le
        have hih := ih ((multilinearSepStepP f.natDegree d prec sepK c (some (done, ws)) p).run O) hl' hnext_inv
        omega
  have hc_from : (multilinearSepFromApproxP f.natDegree d prec sepK c pairs).cost O ≤
      X * (X * C₀ X + (X + 1) * (X * C₀ X)) := by
    unfold multilinearSepFromApproxP
    simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
    refine (hfold_cost pairs (some ([], [])) (fun _ h => h)
      ⟨by simp, fun _ hm => absurd hm List.not_mem_nil, Nat.zero_le _,
       fun _ hm => absurd hm List.not_mem_nil⟩).trans ?_
    exact Nat.mul_le_mul_right _ hM
  simp only [multilinearSepWithPrecP, Prog.cost_bind]
  show (labApproxP f a prec).cost O +
      (multilinearSepFromApproxP f.natDegree d prec sepK ((labApproxP f a prec).run O) pairs).cost O ≤
      G X
  simp only [G]
  exact Nat.add_le_add hc_approx hc_from

theorem cost_multilinearSepP {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (d : ℕ)
      (pairs : List (List (Fin d → Fin f.natDegree) × List (Fin d → Fin f.natDegree))),
      (multilinearSepP f a d pairs).cost O ≤
        K * (inSize f a + f.natDegree ^ d + pairs.length + maxPairLen pairs + d + 2) ^ K := by
  obtain ⟨K, hK⟩ := cost_multilinearSepWithBound_polyB hO hA (polyB_const 4)
  refine ⟨K, fun f a d pairs => ?_⟩
  exact hK f a d 0 _ pairs le_rfl

theorem cost_multilinearSepFamilyP {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (d M : ℕ)
      (pairs : List (List (Fin d → Fin f.natDegree) × List (Fin d → Fin f.natDegree))),
      (multilinearSepFamilyP f a d M pairs).cost O ≤
        K * (inSize f a + f.natDegree ^ d + pairs.length + maxPairLen pairs + d + M + 2) ^ K := by
  have hMfn : PolyB fun X : ℕ => X * X := polyB_mul polyB_id polyB_id
  obtain ⟨K, hK⟩ := cost_multilinearSepWithBound_polyB hO hA hMfn
  refine ⟨K, fun f a d M pairs => ?_⟩
  refine hK f a d M _ pairs ?_
  have hM : M ≤ inSize f a + f.natDegree ^ d + pairs.length + maxPairLen pairs + d + M := by omega
  have hmul : M * M ≤ (inSize f a + f.natDegree ^ d + pairs.length + maxPairLen pairs + d + M) *
      (inSize f a + f.natDegree ^ d + pairs.length + maxPairLen pairs + d + M) :=
    Nat.mul_le_mul hM hM
  exact Nat.mul_le_mul (by omega) hmul

end MultilinearSep

/-!
## 3B. Tight-Precision Labelled Resolvents and Tuple Orbits
-/

section FastResolvents

open Polynomial Equiv GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-- Truncated `32`-bit dyadic approximation `⌊2^32 · q⌋ / 2^32`. -/
def roundFloor32 (q : ℚ) : ℚ :=
  let s : ℤ := (1 : ℤ) <<< 32
  let t : ℤ := (q.num * s) / (q.den : ℤ)
  (t : ℚ) / (s : ℚ)

/-- Componentwise `32`-bit dyadic truncation on `ℚ × ℚ`. -/
def roundFloor32C (z : ℚ × ℚ) : ℚ × ℚ :=
  (roundFloor32 z.1, roundFloor32 z.2)

theorem roundFloor32_zero : roundFloor32 0 = 0 := by
  simp [roundFloor32]

theorem roundFloor32C_zero : roundFloor32C (0, 0) = (0, 0) := by
  simp [roundFloor32C, roundFloor32_zero]

theorem getD_map_roundFloor32C (v : List (ℚ × ℚ)) (i : ℕ) :
    (v.map roundFloor32C).getD i (0, 0) = roundFloor32C (v.getD i (0, 0)) := by
  by_cases hi : i < v.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
      List.getD_eq_getElem _ _ hi]
  · rw [List.getD_eq_default _ _ (by simpa using hi),
      List.getD_eq_default _ _ (by omega), roundFloor32C_zero]

theorem abs_sub_roundFloor32_le (q : ℚ) : |q - roundFloor32 q| ≤ (1 / 2 : ℚ) ^ 32 := by
  unfold roundFloor32
  dsimp only
  have hs_z : ((1 : ℤ) <<< 32) = (2 : ℤ) ^ 32 := by decide
  have hs : (((1 : ℤ) <<< 32 : ℤ) : ℚ) = (2 : ℚ) ^ 32 := by
    rw [hs_z]; norm_cast
  have hs_pos : (0 : ℚ) < (((1 : ℤ) <<< 32 : ℤ) : ℚ) := by rw [hs]; positivity
  have hd_pos : (0 : ℤ) < (q.den : ℤ) := Int.natCast_pos.2 (Nat.pos_of_ne_zero q.den_nz)
  have hd_q : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast hd_pos
  have hmod1 : (0 : ℤ) ≤ (q.num * ((1 : ℤ) <<< 32)) % (q.den : ℤ) :=
    Int.emod_nonneg _ (ne_of_gt hd_pos)
  have hmod2 : (q.num * ((1 : ℤ) <<< 32)) % (q.den : ℤ) < (q.den : ℤ) :=
    Int.emod_lt_of_pos _ hd_pos
  have heq : q - ((((q.num * ((1 : ℤ) <<< 32)) / (q.den : ℤ)) : ℤ) : ℚ) /
      (((1 : ℤ) <<< 32 : ℤ) : ℚ) =
      (((q.num * ((1 : ℤ) <<< 32)) % (q.den : ℤ) : ℤ) : ℚ) /
        ((q.den : ℚ) * (((1 : ℤ) <<< 32 : ℤ) : ℚ)) := by
    have hdiv := Int.ediv_mul_add_emod (q.num * ((1 : ℤ) <<< 32)) (q.den : ℤ)
    have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hdivq : (((q.num * ((1 : ℤ) <<< 32)) / (q.den : ℤ) : ℤ) : ℚ) * (q.den : ℚ) +
        (((q.num * ((1 : ℤ) <<< 32)) % (q.den : ℤ) : ℤ) : ℚ) =
        (q.num : ℚ) * (((1 : ℤ) <<< 32 : ℤ) : ℚ) := by
      exact_mod_cast hdiv
    have hsub : q - ((((q.num * ((1 : ℤ) <<< 32)) / (q.den : ℤ)) : ℤ) : ℚ) /
        (((1 : ℤ) <<< 32 : ℤ) : ℚ) =
        (q.num : ℚ) / (q.den : ℚ) - ((((q.num * ((1 : ℤ) <<< 32)) / (q.den : ℤ)) : ℤ) : ℚ) /
        (((1 : ℤ) <<< 32 : ℤ) : ℚ) := congrArg (· - _) hq
    rw [hsub]
    field_simp [ne_of_gt hd_q, ne_of_gt hs_pos]
    linarith
  rw [heq]
  have hnonneg : 0 ≤ (((q.num * ((1 : ℤ) <<< 32)) % (q.den : ℤ) : ℤ) : ℚ) /
      ((q.den : ℚ) * (((1 : ℤ) <<< 32 : ℤ) : ℚ)) := by
    apply div_nonneg (by exact_mod_cast hmod1) (mul_pos hd_q hs_pos).le
  rw [abs_of_nonneg hnonneg, div_le_iff₀ (mul_pos hd_q hs_pos), hs]
  have hmod2_q : (((q.num * ((1 : ℤ) <<< 32)) % (q.den : ℤ) : ℤ) : ℚ) ≤ (q.den : ℚ) := by
    exact_mod_cast hmod2.le
  calc (((q.num * ((1 : ℤ) <<< 32)) % (q.den : ℤ) : ℤ) : ℚ)
      ≤ (q.den : ℚ) := hmod2_q
    _ = (1 / 2 : ℚ) ^ 32 * ((q.den : ℚ) * (2 : ℚ) ^ 32) := by
        rw [one_div, inv_pow]; field_simp

theorem distSq_comm (z w : ℚ × ℚ) : distSq z w = distSq w z := by
  simp only [distSq]; ring

theorem norm_sub_roundFloor32C_le (z : ℚ × ℚ) :
    ‖toC z - toC (roundFloor32C z)‖ ≤ (2 : ℝ) ^ (-31 : ℤ) := by
  set z' := roundFloor32C z
  have h1 : |((z.1 - z'.1 : ℚ) : ℝ)| ≤ (2 : ℝ) ^ (-32 : ℤ) := by
    have hq : |z.1 - z'.1| ≤ (1 / 2 : ℚ) ^ 32 := abs_sub_roundFloor32_le z.1
    have hr : |((z.1 - z'.1 : ℚ) : ℝ)| ≤ (((1 / 2 : ℚ) ^ 32 : ℚ) : ℝ) := by
      rw [← Rat.cast_abs]; exact_mod_cast hq
    exact hr.trans_eq (by norm_num)
  have h2 : |((z.2 - z'.2 : ℚ) : ℝ)| ≤ (2 : ℝ) ^ (-32 : ℤ) := by
    have hq : |z.2 - z'.2| ≤ (1 / 2 : ℚ) ^ 32 := abs_sub_roundFloor32_le z.2
    have hr : |((z.2 - z'.2 : ℚ) : ℝ)| ≤ (((1 / 2 : ℚ) ^ 32 : ℚ) : ℝ) := by
      rw [← Rat.cast_abs]; exact_mod_cast hq
    exact hr.trans_eq (by norm_num)
  have heq : toC z - toC z' =
      (((z.1 - z'.1 : ℚ) : ℝ) : ℂ) + (((z.2 - z'.2 : ℚ) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [toC, z', roundFloor32C]
  have hsum : ‖toC z - toC z'‖ ≤ |((z.1 - z'.1 : ℚ) : ℝ)| + |((z.2 - z'.2 : ℚ) : ℝ)| := by
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have h2eq : (2 : ℝ) ^ (-32 : ℤ) + (2 : ℝ) ^ (-32 : ℤ) = (2 : ℝ) ^ (-31 : ℤ) := by norm_num
  linarith

theorem distSq_gt_of_roundFloor32 {K : ℕ} (hK : 16 ≤ K) {z w : ℚ × ℚ}
    (h : gtTwoNegPow (distSq (roundFloor32C z) (roundFloor32C w)) 28 = true) :
    (1 / 4 : ℚ) ^ K < distSq z w := by
  rw [gtTwoNegPow_iff] at h
  rw [← Rat.cast_lt (K := ℝ)] at h ⊢
  rw [distSq_cast] at h ⊢
  set z' := roundFloor32C z
  set w' := roundFloor32C w
  have hz := norm_sub_roundFloor32C_le z
  have hw := norm_sub_roundFloor32C_le w
  have hgt : (2 : ℝ) ^ (-14 : ℤ) < ‖toC z' - toC w'‖ := by
    have hcast : (((1 / 2 : ℚ) ^ 28 : ℚ) : ℝ) = ((2 : ℝ) ^ (-14 : ℤ)) ^ 2 := by norm_num
    rw [hcast] at h
    by_contra hle
    push Not at hle
    have := pow_le_pow_left₀ (norm_nonneg _) hle 2
    linarith
  have htri : ‖toC z' - toC w'‖ ≤ ‖toC z' - toC z‖ + ‖toC z - toC w‖ + ‖toC w - toC w'‖ := by
    calc ‖toC z' - toC w'‖ = ‖(toC z' - toC z) + (toC z - toC w) + (toC w - toC w')‖ := by
          congr 1; ring
      _ ≤ _ := norm_add₃_le
  rw [norm_sub_rev (toC z') (toC z)] at htri
  have hdist : (2 : ℝ) ^ (-16 : ℤ) < ‖toC z - toC w‖ := by
    have hc : (2 : ℝ) ^ (-16 : ℤ) ≤ (2 : ℝ) ^ (-14 : ℤ) - 2 * (2 : ℝ) ^ (-31 : ℤ) := by norm_num
    linarith
  have hK_le : (2 : ℝ) ^ (-(K : ℤ)) ≤ (2 : ℝ) ^ (-16 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(K : ℤ)) := by positivity
  have hlt : (2 : ℝ) ^ (-(K : ℤ)) < ‖toC z - toC w‖ := lt_of_le_of_lt hK_le hdist
  have hsq : ((2 : ℝ) ^ (-(K : ℤ))) ^ 2 < ‖toC z - toC w‖ ^ 2 :=
    pow_lt_pow_left₀ hlt hpos.le two_ne_zero
  have hcast : (((1 / 4 : ℚ) ^ K : ℚ) : ℝ) = ((2 : ℝ) ^ (-(K : ℤ))) ^ 2 := by
    rw [quarter_pow_cast, zpow_neg, zpow_natCast]
  rwa [hcast]

private lemma foldl_pairCheckFast {K : ℕ} (v : List (ℚ × ℚ)) :
    ∀ (l : List (ℕ × ℕ)) (b : Bool),
      l.foldl (fun ok p =>
        if !ok then false
        else if p.1 ≤ p.2 then true
        else decide ((1 / 4 : ℚ) ^ K < distSq (v.getD p.1 (0, 0)) (v.getD p.2 (0, 0)))) b = true ↔
        b = true ∧ ∀ p ∈ l, p.2 < p.1 →
          (1 / 4 : ℚ) ^ K < distSq (v.getD p.1 (0, 0)) (v.getD p.2 (0, 0)) := by
  let step := fun (ok : Bool) (p : ℕ × ℕ) =>
    if !ok then false
    else if p.1 ≤ p.2 then true
    else decide ((1 / 4 : ℚ) ^ K < distSq (v.getD p.1 (0, 0)) (v.getD p.2 (0, 0)))
  have hfalse : ∀ l : List (ℕ × ℕ), l.foldl step false = false := by
    intro l
    induction l with
    | nil => rfl
    | cons p l ih => simpa [step] using ih
  intro l
  induction l with
  | nil => intro b; simp
  | cons p l ih =>
    intro b
    rw [List.foldl_cons]
    cases b with
    | false =>
      change l.foldl step false = true ↔ _
      rw [hfalse]
      simp
    | true =>
      by_cases hp : p.1 ≤ p.2
      · have hs : step true p = true := by simp [step, hp]
        change l.foldl step (step true p) = true ↔ _
        rw [hs, ih true]
        simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨fun ⟨ht, hl⟩ => ⟨ht, fun hlt => by omega, hl⟩, fun ⟨ht, _, hl⟩ => ⟨ht, hl⟩⟩
      · by_cases hlt : (1 / 4 : ℚ) ^ K < distSq (v.getD p.1 (0, 0)) (v.getD p.2 (0, 0))
        · have hs : step true p = true := by
            simp only [step, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp, hlt, decide_true]
          change l.foldl step (step true p) = true ↔ _
          rw [hs, ih true]
          simp only [List.mem_cons, forall_eq_or_imp, (by omega : p.2 < p.1), true_imp_iff, hlt,
            true_and]
        · have hs : step true p = false := by
            simp only [step, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp, hlt, decide_false]
          change l.foldl step (step true p) = true ↔ _
          rw [hs, hfalse]
          simp only [Bool.false_eq_true, false_iff, not_and, not_forall, not_lt]
          intro _
          exact ⟨p, List.mem_cons_self, by omega, not_lt.1 hlt⟩

/-- Pairwise distinctness check against `(1 / 4 : ℚ) ^ K` using a `32`-bit dyadic pre-filter,
upper-triangular pair pruning (`p.2 < p.1`), and `gtTwoNegPow` with early exit.

Uncharged local steps: `v.map roundFloor32C`, `idxPairs v.length` (`O(v.length^2)` list cells),
short-circuit checks, and `gtTwoNegPow`. -/
def pairCheckFastP (K : ℕ) (v : List (ℚ × ℚ)) : GProg Bool :=
  let v32 := v.map roundFloor32C
  (idxPairs v.length).foldlM (fun ok p =>
    if !ok then pure false
    else if p.1 ≤ p.2 then pure true
    else if 16 ≤ K && gtTwoNegPow (distSq (v32.getD p.1 (0, 0)) (v32.getD p.2 (0, 0))) 28 then
      pure true
    else do
      let d ← distSqP (v.getD p.1 (0, 0)) (v.getD p.2 (0, 0))
      pure (gtTwoNegPow d (2 * K))) true

theorem run_pairCheckFastP {O : GOracle} (hO : Level0Spec O) (K : ℕ) (v : List (ℚ × ℚ)) :
    (pairCheckFastP K v).run O = true ↔ pairOK ((1 / 4 : ℚ) ^ K) v := by
  have hpow : (1 / 4 : ℚ) ^ K = (1 / 2 : ℚ) ^ (2 * K) := by
    rw [show (1 / 4 : ℚ) = (1 / 2 : ℚ) ^ 2 by norm_num, ← pow_mul]
  have hrun : (pairCheckFastP K v).run O =
      (idxPairs v.length).foldl (fun ok p =>
        if !ok then false
        else if p.1 ≤ p.2 then true
        else decide ((1 / 4 : ℚ) ^ K < distSq (v.getD p.1 (0, 0)) (v.getD p.2 (0, 0)))) true := by
    rw [pairCheckFastP, run_foldlM]
    congr 1
    funext ok p
    cases ok with
    | false => simp
    | true =>
      by_cases hp : p.1 ≤ p.2
      · simp [hp]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp]
        by_cases hpre : 16 ≤ K ∧
            gtTwoNegPow (distSq ((v.map roundFloor32C).getD p.1 (0, 0))
              ((v.map roundFloor32C).getD p.2 (0, 0))) 28 = true
        · have hpre_b : (decide (16 ≤ K) && gtTwoNegPow
              (distSq ((v.map roundFloor32C).getD p.1 (0, 0))
                ((v.map roundFloor32C).getD p.2 (0, 0))) 28) = true :=
            (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hpre.1, hpre.2⟩
          simp only [hpre_b, ↓reduceIte, Prog.run_pure']
          have hgt := distSq_gt_of_roundFloor32 hpre.1 (by
            simpa only [getD_map_roundFloor32C] using hpre.2)
          rw [decide_eq_true hgt]
        · have hpre_b : (decide (16 ≤ K) && gtTwoNegPow
              (distSq ((v.map roundFloor32C).getD p.1 (0, 0))
                ((v.map roundFloor32C).getD p.2 (0, 0))) 28) = false := by
            rw [Bool.and_eq_false_iff]
            rcases not_and_or.1 hpre with h1 | h2
            · exact Or.inl (decide_eq_false h1)
            · exact Or.inr (Bool.eq_false_iff.2 h2)
          simp only [hpre_b, Bool.false_eq_true, ↓reduceIte, Prog.run_bind, run_distSqP hO,
            Prog.run_pure']
          rw [Bool.eq_iff_iff, gtTwoNegPow_iff, decide_eq_true_eq, hpow]
  rw [hrun, foldl_pairCheckFast]
  simp only [true_and]
  constructor
  · intro h i j hi hj hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · have := h (j, i) (mem_idxPairs.2 ⟨hj, hi⟩) hlt
      rwa [distSq_comm] at this
    · exact absurd heq hij
    · exact h (i, j) (mem_idxPairs.2 ⟨hi, hj⟩) hgt
  · intro h p hp hlt
    exact h p.1 p.2 (mem_idxPairs.1 hp).1 (mem_idxPairs.1 hp).2 (ne_of_gt hlt)

theorem cost_pairCheckFastP {O : GOracle} {K₀ : ℕ} (hO : Level0Spec O)
    (hK₀ : ∀ q : Query, O.cost q ≤ K₀ * (q.size + 2) ^ K₀)
    (K : ℕ) (v : List (ℚ × ℚ)) {A : ℕ} (hv : ∀ k, approxSize (v.getD k (0, 0)) ≤ A) :
    (pairCheckFastP K v).cost O ≤ v.length * v.length * (5 * (K₀ * (16 * A + 6) ^ K₀)) := by
  unfold pairCheckFastP
  refine (Prog.cost_foldlM_le (c := 5 * (K₀ * (16 * A + 6) ^ K₀)) O _ _ true fun ok p _ => ?_).trans ?_
  · cases ok with
    | false => simp
    | true =>
      by_cases hp : p.1 ≤ p.2
      · simp [hp]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp]
        split_ifs
        · simp
        · simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
          refine (cost_le_of_allQ_size O hK₀ _ (S := 16 * A + 4)
            (allQ_mono O (P' := fun q => q.size ≤ 16 * A + 4) (fun q hq => by
              have h1 := hv p.1
              have h2 := hv p.2
              omega) _ (allQ_distSqP hO _ _))).trans ?_
          rw [queries_distSqP]
  · rw [length_idxPairs]

/-- Maximum constant bit length across the gates of an SLP. -/
def slpConstBitsMax {n : ℕ} (P : SLP n) : ℕ :=
  P.gates.foldl (fun m g => match g with | .const c => max m (bitLen c) | _ => m) 0

theorem bitLen_mem_le_slpConstBitsMax {n : ℕ} (P : SLP n) {c : ℤ}
    (hc : SLPGate.const c ∈ P.gates) : bitLen c ≤ slpConstBitsMax P := by
  have hgen : ∀ (gs : List (SLPGate n)) (m₀ : ℕ),
      m₀ ≤ gs.foldl (fun m g => match g with | .const c => max m (bitLen c) | _ => m) m₀ ∧
      ∀ c, SLPGate.const c ∈ gs →
        bitLen c ≤ gs.foldl (fun m g => match g with | .const c => max m (bitLen c) | _ => m) m₀ := by
    intro gs
    induction gs with
    | nil => intro m₀; simp
    | cons g gs ih =>
      intro m₀
      rw [List.foldl_cons]
      cases g with
      | const c' =>
        obtain ⟨h1, h2⟩ := ih (max m₀ (bitLen c'))
        refine ⟨(le_max_left _ _).trans h1, fun c hc' => ?_⟩
        rcases List.mem_cons.1 hc' with hEq | hMem
        · cases hEq; exact (le_max_right _ _).trans h1
        · exact h2 c hMem
      | var _ =>
        obtain ⟨h1, h2⟩ := ih m₀
        exact ⟨h1, fun c hc' => h2 c (by rcases List.mem_cons.1 hc' with h | h <;> [cases h; exact h])⟩
      | add _ _ =>
        obtain ⟨h1, h2⟩ := ih m₀
        exact ⟨h1, fun c hc' => h2 c (by rcases List.mem_cons.1 hc' with h | h <;> [cases h; exact h])⟩
      | sub _ _ =>
        obtain ⟨h1, h2⟩ := ih m₀
        exact ⟨h1, fun c hc' => h2 c (by rcases List.mem_cons.1 hc' with h | h <;> [cases h; exact h])⟩
      | mul _ _ =>
        obtain ⟨h1, h2⟩ := ih m₀
        exact ⟨h1, fun c hc' => h2 c (by rcases List.mem_cons.1 hc' with h | h <;> [cases h; exact h])⟩
  exact (hgen P.gates 0).2 c hc

theorem slpConstBitsMax_le_size {n : ℕ} (P : SLP n) : slpConstBitsMax P ≤ P.size := by
  have hgen : ∀ (gs : List (SLPGate n)) (m₀ : ℕ),
      gs.foldl (fun m g => match g with | .const c => max m (bitLen c) | _ => m) m₀ ≤
        max m₀ (gs.map SLPGate.constBits).sum := by
    intro gs
    induction gs with
    | nil => intro m₀; simp
    | cons g gs ih =>
      intro m₀
      rw [List.foldl_cons, List.map_cons, List.sum_cons]
      cases g with
      | const c =>
        have h1 := ih (max m₀ (bitLen c))
        simp only [SLPGate.constBits]
        omega
      | var _ => exact (ih m₀).trans (by simp [SLPGate.constBits])
      | add _ _ => exact (ih m₀).trans (by simp [SLPGate.constBits])
      | sub _ _ => exact (ih m₀).trans (by simp [SLPGate.constBits])
      | mul _ _ => exact (ih m₀).trans (by simp [SLPGate.constBits])
  have h := hgen P.gates 0
  simp only [Nat.zero_max] at h
  unfold slpConstBitsMax SLP.size
  omega

/-- Maximum `slpConstBitsMax` over a list of SLPs. -/
def slpListConstBitsMax {n : ℕ} (EL : List (SLP n)) : ℕ :=
  EL.foldl (fun m P => max m (slpConstBitsMax P)) 0

/-- Maximum degree over a list of SLPs. -/
def slpListDegMax {n : ℕ} (EL : List (SLP n)) : ℕ :=
  EL.foldl (fun m P => max m P.deg) 0

/-- Maximum depth over a list of SLPs. -/
def slpListDepthMax {n : ℕ} (EL : List (SLP n)) : ℕ :=
  EL.foldl (fun m P => max m P.depth) 0

private lemma foldl_max_spec {α : Type*} (f : α → ℕ) (l : List α) (m₀ : ℕ) :
    m₀ ≤ l.foldl (fun m x => max m (f x)) m₀ ∧
    ∀ x ∈ l, f x ≤ l.foldl (fun m x => max m (f x)) m₀ := by
  induction l generalizing m₀ with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (max m₀ (f x))
    refine ⟨(le_max_left _ _).trans h1, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact (le_max_right _ _).trans h1
    · exact h2 y hy

private lemma foldl_max_le_sum {α : Type*} (f : α → ℕ) (l : List α) (m₀ : ℕ) :
    l.foldl (fun m x => max m (f x)) m₀ ≤ max m₀ (l.map f).sum := by
  induction l generalizing m₀ with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, List.map_cons, List.sum_cons]
    exact (ih (max m₀ (f x))).trans (by omega)

theorem slpConstBitsMax_mem_le {n : ℕ} {EL : List (SLP n)} {P : SLP n} (hP : P ∈ EL) :
    slpConstBitsMax P ≤ slpListConstBitsMax EL :=
  (foldl_max_spec slpConstBitsMax EL 0).2 P hP

theorem deg_mem_le_slpListDegMax {n : ℕ} {EL : List (SLP n)} {P : SLP n} (hP : P ∈ EL) :
    P.deg ≤ slpListDegMax EL :=
  (foldl_max_spec SLP.deg EL 0).2 P hP

theorem depth_mem_le_slpListDepthMax {n : ℕ} {EL : List (SLP n)} {P : SLP n} (hP : P ∈ EL) :
    P.depth ≤ slpListDepthMax EL :=
  (foldl_max_spec SLP.depth EL 0).2 P hP

theorem slpListConstBitsMax_le_sum {n : ℕ} (EL : List (SLP n)) :
    slpListConstBitsMax EL ≤ (EL.map slpMeasure).sum := by
  refine (foldl_max_le_sum slpConstBitsMax EL 0).trans ?_
  simp only [Nat.zero_max]
  exact List.sum_le_sum fun P _ => (slpConstBitsMax_le_size P).trans (by unfold slpMeasure; omega)

theorem slpListDegMax_le_sum {n : ℕ} (EL : List (SLP n)) :
    slpListDegMax EL ≤ (EL.map slpMeasure).sum := by
  refine (foldl_max_le_sum SLP.deg EL 0).trans ?_
  simp only [Nat.zero_max]
  exact List.sum_le_sum fun P _ => by unfold slpMeasure; omega

theorem slpListDepthMax_le_sum {n : ℕ} (EL : List (SLP n)) :
    slpListDepthMax EL ≤ (EL.map slpMeasure).sum := by
  refine (foldl_max_le_sum SLP.depth EL 0).trans ?_
  simp only [Nat.zero_max]
  exact List.sum_le_sum fun P _ => (depth_le_size P).trans (by unfold slpMeasure; omega)

theorem norm_slpVal_le_of_bounds {f : ℤ[X]} (hm : f.Monic) (ℓ : Labelling f)
    (cExp degB : ℕ) (hcExp_s : polySize f + 1 ≤ cExp) (hcExp_2 : 2 ≤ cExp)
    (E : SLP f.natDegree) (hdeg : E.deg ≤ degB)
    (hconst : ∀ c, SLPGate.const c ∈ E.gates → ‖(c : ℂ)‖ ≤ 2 ^ cExp) :
    ‖slpVal ℓ E‖ ≤ 2 ^ (cExp * degB) := by
  set x : Fin f.natDegree → ℂ := fun k => (ℓ k : ℂ)
  set C : ℝ := 2 ^ cExp
  have hC : (2 : ℝ) ≤ C := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ cExp := pow_le_pow_right₀ (by norm_num) (by omega)
  have hC1 : (1 : ℝ) ≤ C := by linarith
  have hxC : ∀ k, ‖x k‖ ≤ C := fun k =>
    (norm_root_le hm (ℓ k).2).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hscan := SLP.scan_mag_deg x hC hxC E.gates [] [] rfl hconst (fun i => by simp)
  have hval : ∀ v ∈ E.values x, ‖v‖ ≤ 2 ^ (cExp * degB) := by
    intro v hv
    simp only [SLP.values] at hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have := hscan i
    rw [List.getD_eq_getElem _ _ hi] at this
    have h1 := this.trans (pow_le_pow_right₀ hC1 ((getD_le_foldr_max _ _).trans hdeg))
    simpa [C, ← pow_mul] using h1
  exact norm_eval_le_of_values E x (by positivity) hval

theorem evalApprox_err_of_bounds {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (cExp degB depthB : ℕ) (hcExp_s : polySize f + 1 ≤ cExp) (hcExp_2 : 2 ≤ cExp)
    (E : SLP f.natDegree) (hdeg : E.deg ≤ degB) (hdepth : E.depth ≤ depthB)
    (hconst : ∀ c, SLPGate.const c ∈ E.gates → ‖(c : ℂ)‖ ≤ 2 ^ cExp)
    (p q_approx K_target : ℕ) (hpq : p ≤ q_approx)
    (hp : K_target + (depthB * (2 + cExp * degB) + 1) ≤ p) :
    ‖toC (E.evalApprox p fun i => ((labApproxP f a q_approx).run O).getD i (0, 0)) -
      slpVal ℓ E‖ ≤ ((2 : ℝ) ^ K_target)⁻¹ := by
  have hm := hg.1
  obtain ⟨-, hc⟩ := labApprox_spec hO hg q_approx
  set x : Fin f.natDegree → ℂ := fun k => (ℓ k : ℂ)
  set y : Fin f.natDegree → ℚ × ℚ := fun i => ((labApproxP f a q_approx).run O).getD i (0, 0)
  have hroot : ∀ k, ‖x k‖ ≤ 2 ^ polySize f := fun k => norm_root_le hm (ℓ k).2
  have hxy : ∀ k : Fin f.natDegree, ‖toC (y k) - x k‖ ≤ ((2 : ℝ) ^ p)⁻¹ := fun k => by
    have h1 := (hc k).le
    have h2 : (2 : ℝ) ^ (-(q_approx : ℤ)) ≤ (2 : ℝ) ^ (-(p : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h3 := h1.trans h2
    rwa [zpow_neg, zpow_natCast] at h3
  set C : ℝ := 2 ^ cExp
  have hC : (2 : ℝ) ≤ C := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ cExp := pow_le_pow_right₀ (by norm_num) (by omega)
  have hC1 : (1 : ℝ) ≤ C := by linarith
  have hxC : ∀ k, ‖x k‖ ≤ C := fun k =>
    (hroot k).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hscan := SLP.scan_mag_deg x hC hxC E.gates [] [] rfl hconst (fun i => by simp)
  have hval : ∀ v ∈ E.values x, ‖v‖ ≤ C ^ degB := by
    intro v hv
    simp only [SLP.values] at hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have := hscan i
    rw [List.getD_eq_getElem _ _ hi] at this
    exact this.trans (pow_le_pow_right₀ hC1 ((getD_le_foldr_max _ _).trans hdeg))
  set B : ℝ := C ^ degB
  have hB : (1 : ℝ) ≤ B := one_le_pow₀ hC1
  have hB_eq : 4 * B = (2 : ℝ) ^ (2 + cExp * degB) := by
    simp only [B, C, ← pow_mul]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
  set errExp := depthB * (2 + cExp * degB) + 1
  have hE_le : (4 * B) ^ E.depth * (((2 : ℝ) ^ p)⁻¹ + (2 : ℝ) ^ (-(p : ℤ))) ≤
      ((2 : ℝ) ^ p)⁻¹ * (2 : ℝ) ^ errExp := by
    rw [zpow_neg, zpow_natCast, hB_eq]
    have hpow : ((2 : ℝ) ^ (2 + cExp * degB)) ^ E.depth ≤
        (2 : ℝ) ^ (depthB * (2 + cExp * degB)) := by
      calc ((2 : ℝ) ^ (2 + cExp * degB)) ^ E.depth
          ≤ ((2 : ℝ) ^ (2 + cExp * degB)) ^ depthB :=
            pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hdepth
        _ = (2 : ℝ) ^ (depthB * (2 + cExp * degB)) := by rw [← pow_mul, mul_comm]
    have h2inv : ((2 : ℝ) ^ p)⁻¹ + ((2 : ℝ) ^ p)⁻¹ = ((2 : ℝ) ^ p)⁻¹ * 2 := by ring
    rw [h2inv]
    calc ((2 : ℝ) ^ (2 + cExp * degB)) ^ E.depth * (((2 : ℝ) ^ p)⁻¹ * 2)
        ≤ (2 : ℝ) ^ (depthB * (2 + cExp * degB)) * (((2 : ℝ) ^ p)⁻¹ * 2) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = ((2 : ℝ) ^ p)⁻¹ * (2 : ℝ) ^ errExp := by
          simp only [errExp, pow_succ]; ring
  have hgoal_le : ((2 : ℝ) ^ p)⁻¹ * (2 : ℝ) ^ errExp ≤ ((2 : ℝ) ^ K_target)⁻¹ := by
    calc ((2 : ℝ) ^ p)⁻¹ * (2 : ℝ) ^ errExp
        ≤ ((2 : ℝ) ^ p)⁻¹ * (2 : ℝ) ^ (p - K_target) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      _ = ((2 : ℝ) ^ K_target)⁻¹ := by
          have hadd : p = K_target + (p - K_target) := by omega
          nth_rw 1 [hadd]
          rw [pow_add, mul_inv]
          field_simp
  have hsmall : (4 * B) ^ E.depth * (((2 : ℝ) ^ p)⁻¹ + (2 : ℝ) ^ (-(p : ℤ))) ≤ 1 :=
    (hE_le.trans hgoal_le).trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  exact (SLP.norm_evalApprox_sub_eval_le E x y p hB (by positivity) hxy hval hsmall).trans
    (hE_le.trans hgoal_le)

/-- Compute the integer polynomial `∏_j (X - E_j(α))` from precomputed root approximations `c`.

Uncharged local steps: `E.map (evalApprox P)` (`O(Σ_j size E_j)` rounded complex operations,
charged by `stepsLinP`). -/
def symPolySLPFastOfApproxP {n : ℕ} (c : List (ℚ × ℚ)) (P : ℕ) (E : List (SLP n)) :
    GProg ℤ[X] := do
  stepsLinP ((E.map SLP.size).sum + 1)
  let vals := E.map fun Q => Q.evalApprox P fun i => c.getD i (0, 0)
  let pc ← prodLinP vals
  let zs ← roundListP pc
  pure (intPoly zs)

theorem run_symPolySLPFastOfApproxP {O : GOracle} (hO : Level0Spec O) {n : ℕ}
    (c : List (ℚ × ℚ)) (P : ℕ) (E : List (SLP n)) :
    (symPolySLPFastOfApproxP c P E).run O =
      intPoly ((prodLin (E.map fun Q => Q.evalApprox P fun i => c.getD i (0, 0))).map
        fun z => round z.1) := by
  simp only [symPolySLPFastOfApproxP, Prog.run_bind, run_prodLinP hO,
    run_roundListP hO, Prog.run_pure']

theorem symPolySLPFastOfApproxP_spec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (c : List (ℚ × ℚ)) (P V : ℕ) (E : List (SLP f.natDegree))
    (hstab : ∀ π ∈ GalLab f ℓ, (E.map fun Q => slpVal ℓ (Q.relabel π) : Multiset ℂ) =
      (E.map (slpVal ℓ) : Multiset ℂ))
    (hV : ∀ Q ∈ E, ‖slpVal ℓ Q‖ ≤ 2 ^ V)
    (herr : ∀ Q ∈ E, ‖toC (Q.evalApprox P fun i => c.getD i (0, 0)) - slpVal ℓ Q‖ ≤
      ((2 : ℝ) ^ (Nat.size E.length + (V + 2) * E.length + 2))⁻¹) :
    ((symPolySLPFastOfApproxP c P E).run O).map (Int.castRingHom ℂ) =
      (E.map fun Q => X - C (slpVal ℓ Q)).prod := by
  have ⟨hm, hirr, _, _⟩ := hg
  have hsep : (fQ f).Separable := (irreducible_map_rat hm.isPrimitive hirr).separable
  set E' := E.map SLP.toMvPolynomial
  have hstab' : ∀ π ∈ GalLab f ℓ, (E'.map fun Ej => exprVal ℓ (MvPolynomial.rename π Ej) :
      Multiset ℂ) = (E'.map (exprVal ℓ) : Multiset ℂ) := by
    intro π hπ
    have h := hstab π hπ
    simp only [E', List.map_map]
    convert h using 2
    · congr 1; funext Q; exact (slpVal_relabel_eq_exprVal_rename ℓ Q π).symm
    · congr 1; funext Q; exact (slpVal_eq_exprVal ℓ Q).symm
  obtain ⟨R, -, hR⟩ := exists_int_poly_of_stable hm hsep ℓ E' hstab'
  have hR' : R.map (Int.castRingHom ℂ) = (E.map fun Q => X - C (slpVal ℓ Q)).prod := by
    rw [hR, List.map_map]
    congr 1
    refine List.map_congr_left fun Q _ => ?_
    simp [slpVal_eq_exprVal]
  set y : Fin f.natDegree → ℚ × ℚ := fun i => c.getD i (0, 0)
  set vals := E.map fun Q => Q.evalApprox P y
  rw [run_symPolySLPFastOfApproxP hO, intPoly_round_eq, length_prodLin, List.length_map,
    Nat.add_sub_cancel, cpoly_prodLin]
  set M := E.length
  set e : Fin M → ℂ := fun i => slpVal ℓ E[i]
  set e' : Fin M → ℂ := fun i => toC (E[i].evalApprox P y)
  have hval : (vals.map fun z => X - C (toC z)).prod = ∏ i ∈ Finset.univ, (X - C (e' i)) := by
    rw [List.map_map, list_prod_eq_fin_prod]; rfl
  have hRf : R.map (Int.castRingHom ℂ) = ∏ i ∈ Finset.univ, (X - C (e i)) := by
    rw [hR', list_prod_eq_fin_prod]
  rw [hval]
  have hbnd : ∀ i ∈ (Finset.univ : Finset (Fin M)), ‖e i‖ ≤ 2 ^ V := fun i _ =>
    hV E[i] (List.getElem_mem i.2)
  set errK := Nat.size M + (V + 2) * M + 2
  set δ : ℝ := ((2 : ℝ) ^ errK)⁻¹
  have herr_i : ∀ i ∈ (Finset.univ : Finset (Fin M)), ‖e' i - e i‖ ≤ δ := fun i _ =>
    herr E[i] (List.getElem_mem i.2)
  have hsmall : (1 + ((2 : ℝ) ^ V + δ)) ^ (Finset.univ : Finset (Fin M)).card -
      (1 + (2 : ℝ) ^ V) ^ (Finset.univ : Finset (Fin M)).card < 1 / 2 := by
    rw [Finset.card_univ, Fintype.card_fin]
    set B : ℝ := 2 ^ V
    have hB : 0 ≤ B := by positivity
    have hδ0 : 0 ≤ δ := by positivity
    have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    refine lt_of_le_of_lt (one_add_pow_sub_le hB hδ0 hδ1 M) ?_
    have h2B : 2 + B ≤ 2 ^ (V + 2) := by
      have : (1 : ℝ) ≤ B := one_le_pow₀ (by norm_num)
      rw [pow_add]; simp only [B]; nlinarith
    have hpow : (2 + B) ^ (M - 1) ≤ (2 : ℝ) ^ ((V + 2) * M) := by
      calc (2 + B) ^ (M - 1) ≤ (2 ^ (V + 2)) ^ (M - 1) := pow_le_pow_left₀ (by positivity) h2B _
        _ ≤ (2 ^ (V + 2)) ^ M := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (Nat.sub_le _ _)
        _ = _ := by rw [← pow_mul]
    have hM : (M : ℝ) ≤ 2 ^ Nat.size M := by exact_mod_cast (Nat.lt_size_self M).le
    calc (M : ℝ) * δ * (2 + B) ^ (M - 1)
        ≤ 2 ^ Nat.size M * δ * 2 ^ ((V + 2) * M) := by gcongr
      _ = 2 ^ (Nat.size M + (V + 2) * M) * ((2 : ℝ) ^ (Nat.size M + (V + 2) * M + 2))⁻¹ := by
          simp only [δ, errK, pow_add]; ring
      _ = 1 / 4 := by
          rw [pow_add (2 : ℝ) (Nat.size M + (V + 2) * M) 2,
            pow_add (2 : ℝ) (Nat.size M) ((V + 2) * M)]
          field_simp
          norm_num
      _ < 1 / 2 := by norm_num
  have key := roundPoly_prod_eq Finset.univ e e' hRf (by positivity) (by positivity) hbnd herr_i
    hsmall
  rw [Finset.card_univ, Fintype.card_fin] at key
  rw [key, hR']

theorem symPolySLPFastOfApproxP_cost {O : GOracle} {K₀ : ℕ} (hO : Level0Spec O)
    (hK₀ : ∀ q : Query, O.cost q ≤ K₀ * (q.size + 2) ^ K₀)
    {n : ℕ} (c : List (ℚ × ℚ)) (P : ℕ) (E : List (SLP n))
    {X W PB : ℕ} (hM : E.length ≤ X) (hmeas : (E.map slpMeasure).sum ≤ X)
    (hcW : ∀ i, approxSize (c.getD i (0, 0)) ≤ W) (hP : P ≤ PB) :
    let m := (X + W + 2) * X
    let S1 := prodSize X 1 m PB
    let S2 := 1 + X * (m + 2) + 2 * (X * PB) + 4
    polySize ((symPolySLPFastOfApproxP c P E).run O) ≤ (X + 1) * (S2 + 1) + 2 ∧
    (symPolySLPFastOfApproxP c P E).cost O ≤
      (X + 1) * (K₀ * 3 ^ K₀) + X * (8 * (X + 1)) * (K₀ * (S1 + 2) ^ K₀) +
        (X + 1) * (K₀ * (S2 + 2) ^ K₀) := by
  intro m S1 S2
  have hmemX : ∀ Q ∈ E, Q.size ≤ X ∧ Q.deg ≤ X := fun Q hQ => by
    have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := slpMeasure) hQ)
    have h2 : Q.size + Q.deg = slpMeasure Q := rfl
    omega
  set y : Fin n → ℚ × ℚ := fun i => c.getD i (0, 0)
  have hy : ∀ i, approxSize (y i) ≤ W := fun i => hcW i.1
  set vals := E.map fun Q => Q.evalApprox P y
  have hvlen : vals.length = E.length := List.length_map _
  have hvals : ∀ v ∈ vals, CSmall (2 ^ P) 1 m v := by
    intro v hv
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hv
    exact cSmall_evalApprox Q P y hy (hmemX Q hQ).1 (hmemX Q hQ).2
  have hD0 : 0 < 2 ^ P := by positivity
  have hDd : 2 ^ P ≤ 2 ^ PB := Nat.pow_le_pow_right (by norm_num) hP
  have hpc := cSmall_prodLin vals hvals
  rw [hvlen] at hpc
  have hround : ∀ z ∈ prodLin vals, ratSize z.1 ≤ S2 := by
    intro z hz
    have h := ratSize_le_of_small hD0 hDd (hpc z hz).1
    have e1 : E.length * 1 ≤ X := by omega
    have e2 : 1 + E.length * (m + 2) ≤ 1 + X * (m + 2) := by
      have := Nat.mul_le_mul_right (m + 2) hM; omega
    have e3 : E.length * 1 * PB ≤ X * PB := Nat.mul_le_mul_right _ e1
    simp only [S2]; omega
  constructor
  · rw [run_symPolySLPFastOfApproxP hO]
    refine (polySize_intPoly_le _).trans ?_
    have hz : ∀ z ∈ prodLin vals, bitLen (round z.1) ≤ S2 + 1 := fun z hz =>
      (bitLen_round_le z.1).trans (by have := hround z hz; omega)
    have hsum := List.sum_le_sum (l := prodLin vals) (f := fun z => bitLen (round z.1))
      (g := fun _ => S2 + 1) hz
    rw [List.map_map] at *
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, length_prodLin, hvlen] at hsum
    have : (E.length + 1) * (S2 + 1) ≤ (X + 1) * (S2 + 1) := Nat.mul_le_mul_right _ (by omega)
    change ((prodLin vals).map fun z => bitLen (round z.1)).sum + 2 ≤ _
    omega
  · have hc2 : (stepsLinP ((E.map SLP.size).sum + 1)).cost O ≤ (X + 1) * (K₀ * 3 ^ K₀) := by
      refine (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ ?_)
      have : (E.map SLP.size).sum ≤ (E.map slpMeasure).sum :=
        List.sum_le_sum fun Q _ => by
          have h2 : Q.size + Q.deg = slpMeasure Q := rfl
          omega
      omega
    have hc3 : (prodLinP vals).cost O ≤ X * (8 * (X + 1)) * (K₀ * (S1 + 2) ^ K₀) := by
      refine (cost_le_of_allQ_size O hK₀ _ ?_).trans (Nat.mul_le_mul_right _ ?_)
      · refine allQ_mono O (fun q hq => ?_) _ (allQ_prodLinP hO hD0 hDd vals hvals)
        have := prodSize_mono (M := vals.length) (M' := X) (K := 1) (K' := 1) (Me := m)
          (Me' := m) (d := PB) (d' := PB) (by omega) le_rfl le_rfl le_rfl
        simp only [S1]; omega
      · refine (queries_prodLinP vals).trans ?_
        rw [hvlen]
        exact Nat.mul_le_mul hM (Nat.mul_le_mul_left _ (by omega))
    have hc4 : (roundListP (prodLin vals)).cost O ≤ (X + 1) * (K₀ * (S2 + 2) ^ K₀) := by
      refine (cost_le_of_allQ_size O hK₀ _ ?_).trans (Nat.mul_le_mul_right _ ?_)
      · rw [roundListP, allQ_mapM]
        intro z hz
        change Query.size (.prim (.qround z.1)) ≤ S2 ∧ True
        exact ⟨by simp only [Query.size, PrimOp.size]; exact hround z hz, trivial⟩
      · rw [queries_roundListP, length_prodLin, hvlen]; omega
    simp only [symPolySLPFastOfApproxP, Prog.cost_bind, Prog.cost_pure', run_prodLinP hO]
    change (stepsLinP ((E.map SLP.size).sum + 1)).cost O +
      ((prodLinP vals).cost O + ((roundListP (prodLin vals)).cost O + 0)) ≤ _
    omega

/-- Labelled resolvent builder using `gtTwoNegPow` and tight SLP magnitude/error exponents.

Uncharged local steps: computing tight SLP degree/depth/constant-bit bounds, `SLP.evalApprox`
across `EL`, and `gtTwoNegPow` inside `pairCheckFastP`. -/
def labResFastP (f : ℤ[X]) (a : List (ℚ × ℚ)) (N : ℕ) (E : Fin N → SLP f.natDegree) :
    GProg (Option (ℤ[X] × List (ℚ × ℚ))) := do
  let EL := List.ofFn E
  let cExp := max (polySize f + 1) (max 2 (slpListConstBitsMax EL))
  let degB := slpListDegMax EL
  let depthB := slpListDepthMax EL
  let V := cExp * degB
  let errExp := depthB * (2 + V) + 1
  let sepK := (V + 1) * (N * N)
  let precSep := sepK + 3 + errExp
  let cSep ← labApproxP f a precSep
  stepsLinP ((EL.map SLP.size).sum + 1)
  let valsSep := EL.map fun P => P.evalApprox precSep fun i => cSep.getD i (0, 0)
  let ok ← pairCheckFastP (sepK + 1) valsSep
  if !ok then
    pure none
  else
    let symPrec := Nat.size N + (V + 2) * N + errExp + 2
    let cSym ← if symPrec ≤ precSep then pure cSep else labApproxP f a symPrec
    let H ← symPolySLPFastOfApproxP cSym symPrec EL
    pure (some (H, valsSep))

theorem labResFastP_spec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (N : ℕ) (E : Fin N → SLP f.natDegree)
    (hstab : ∀ π ∈ GalLab f ℓ, (Finset.univ.val.map fun j => slpVal ℓ ((E j).relabel π)) =
      Finset.univ.val.map fun j => slpVal ℓ (E j)) :
    ((labResFastP f a N E).run O = none ↔ ¬ Function.Injective fun j => slpVal ℓ (E j)) ∧
      ∀ H b, (labResFastP f a N E).run O = some (H, b) →
        H.map (Int.castRingHom ℂ) = ∏ j, (X - C (slpVal ℓ (E j))) ∧
        ApproxLabels b fun j => slpVal ℓ (E j) := by
  classical
  set EL := List.ofFn E
  set cExp := max (polySize f + 1) (max 2 (slpListConstBitsMax EL))
  set degB := slpListDegMax EL
  set depthB := slpListDepthMax EL
  set V := cExp * degB
  set errExp := depthB * (2 + V) + 1
  set sepK := (V + 1) * (N * N)
  set precSep := sepK + 3 + errExp
  set cSep := (labApproxP f a precSep).run O
  set valsSep := EL.map fun P => P.evalApprox precSep fun i => cSep.getD i (0, 0)
  set symPrec := Nat.size N + (V + 2) * N + errExp + 2
  have hcExp_s : polySize f + 1 ≤ cExp := le_max_left _ _
  have hcExp_2 : 2 ≤ cExp := le_trans (le_max_left _ _) (le_max_right _ _)
  have hmem_EL : ∀ j : Fin N, E j ∈ EL := fun j => (List.mem_ofFn' _ _).2 ⟨j, rfl⟩
  have hconst_all : ∀ P ∈ EL, ∀ c, SLPGate.const c ∈ P.gates → ‖(c : ℂ)‖ ≤ 2 ^ cExp := by
    intro P hP c hc
    have hb1 : bitLen c ≤ slpConstBitsMax P := bitLen_mem_le_slpConstBitsMax P hc
    have hb2 : slpConstBitsMax P ≤ slpListConstBitsMax EL := slpConstBitsMax_mem_le hP
    have hb3 : slpListConstBitsMax EL ≤ cExp := le_trans (le_max_right _ _) (le_max_right _ _)
    rw [Complex.norm_intCast]
    exact (abs_int_le_two_pow_bitLen c).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hval_le : ∀ P ∈ EL, ‖slpVal ℓ P‖ ≤ 2 ^ V := fun P hP =>
    norm_slpVal_le_of_bounds hg.1 ℓ cExp degB hcExp_s hcExp_2 P
      (deg_mem_le_slpListDegMax hP) (hconst_all P hP)
  have herr_sep : ∀ j : Fin N, ‖toC (valsSep.getD j (0, 0)) - slpVal ℓ (E j)‖ ≤
      ((2 : ℝ) ^ (sepK + 3))⁻¹ := by
    intro j
    have hvlen : valsSep.length = N := by simp [valsSep, EL]
    have hget : valsSep.getD j (0, 0) =
        (E j).evalApprox precSep fun i => cSep.getD i (0, 0) := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      simp [valsSep, EL]
    rw [hget]
    exact evalApprox_err_of_bounds hO hg cExp degB depthB hcExp_s hcExp_2 (E j)
      (deg_mem_le_slpListDegMax (hmem_EL j)) (depth_mem_le_slpListDepthMax (hmem_EL j))
      (hconst_all (E j) (hmem_EL j)) precSep precSep (sepK + 3) le_rfl le_rfl
  have hsep_dist : ∀ {i j : Fin N}, slpVal ℓ (E i) ≠ slpVal ℓ (E j) →
      ((2 : ℝ) ^ sepK)⁻¹ ≤ ‖slpVal ℓ (E i) - slpVal ℓ (E j)‖ := by
    intro i j hij
    let Lf := rootField (fQ f) ℂ
    have hsep_f : (fQ f).Separable := (irreducible_map_rat hg.1.isPrimitive hg.2.1).separable
    have : IsGalois ℚ Lf := isGalois_adjoin_rootSet (fQ f) hsep_f (IsAlgClosed.splits _)
    have : FiniteDimensional ℚ Lf := finiteDimensional_adjoin_rootSet (fQ f) (IsAlgClosed.splits _)
    let Eset : Finset ℂ := Finset.univ.image fun k => slpVal ℓ (E k)
    have hEL : ∀ e ∈ Eset, e ∈ Lf := by
      intro e he
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 he
      rw [slpVal_eq_exprVal]
      exact exprVal_mem_rootField ℓ (E k).toMvPolynomial
    have hcc : ConjClosed Eset := by
      rw [conjClosed_iff_galStable Lf hEL]
      intro σ x hx
      obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hx
      have hxk : x = MvPolynomial.aeval (labL ℓ) (E k).toMvPolynomial := by
        apply Subtype.ext
        rw [coe_aeval_labL, ← slpVal_eq_exprVal]
        exact hk.symm
      rw [hxk, algEquiv_aeval_labL, coe_aeval_labL]
      have h := hstab _ (permOfAut_mem (fQ f) ℂ ℓ σ)
      have hk' : slpVal ℓ ((E k).relabel (permOfAut (fQ f) ℂ ℓ σ)) ∈
          (Finset.univ.val.map fun m => slpVal ℓ (E m)) := by
        rw [← h]; exact Multiset.mem_map.2 ⟨k, by simp, rfl⟩
      obtain ⟨k', -, hk'eq⟩ := Multiset.mem_map.1 hk'
      rw [← slpVal_relabel_eq_exprVal_rename, ← hk'eq]
      exact Finset.mem_image.2 ⟨k', Finset.mem_univ _, rfl⟩
    have hint : ∀ e ∈ Eset, IsIntegral ℤ e := by
      intro e he
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 he
      rw [slpVal_eq_exprVal]
      exact isIntegral_exprVal hg.1 ℓ (E k).toMvPolynomial
    have hB1 : (1 : ℝ) ≤ 2 ^ V := one_le_pow₀ (by norm_num)
    have hEB : ∀ e ∈ Eset, ‖e‖ ≤ 2 ^ V := by
      intro e he
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 he
      exact hval_le (E k) (hmem_EL k)
    have hcard : Eset.card ≤ N := (Finset.card_image_le).trans (by simp)
    have hsep := separation_of_card_le hcc hint hB1 hEB hcard
      (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
      (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩) hij
    have hpow_eq : ((2 * (2 : ℝ) ^ V) ^ (N ^ 2)) = (2 : ℝ) ^ sepK := by
      rw [← pow_succ', ← pow_mul]
      congr 1
      simp only [sepK, sq]
    rwa [hpow_eq] at hsep
  have hcheck : (pairCheckFastP (sepK + 1) valsSep).run O = true ↔
      Function.Injective fun j => slpVal ℓ (E j) := by
    set u : ℝ := ((2 : ℝ) ^ sepK)⁻¹
    have hu : 0 < u := by positivity
    have hvlen : valsSep.length = N := by simp [valsSep, EL]
    have herr : ∀ j : Fin N, ‖toC (valsSep.getD j (0, 0)) - slpVal ℓ (E j)‖ ≤ u / 8 := fun j => by
      refine (herr_sep j).trans (le_of_eq ?_)
      simp only [u]; rw [pow_add, mul_inv]; norm_num; ring
    have hθ : ((((1 / 4 : ℚ) ^ (sepK + 1)) : ℚ) : ℝ) = (u / 2) ^ 2 := by
      rw [quarter_pow_cast']
      congr 1
      simp only [u, pow_succ, mul_inv]
      ring
    rw [run_pairCheckFastP hO]
    constructor
    · intro hok i j hij
      by_contra hne
      have h1 := hok i j (by rw [hvlen]; exact i.2) (by rw [hvlen]; exact j.2)
        (fun h => hne (Fin.ext h))
      rw [← Rat.cast_lt (K := ℝ), distSq_cast, hθ] at h1
      have e1 := herr i
      have e2 := herr j
      have : ‖toC (valsSep.getD i (0, 0)) - toC (valsSep.getD j (0, 0))‖ ≤ u / 4 := by
        have := norm_sub_le_norm_sub_add_norm_sub (toC (valsSep.getD i (0, 0))) (slpVal ℓ (E j))
          (toC (valsSep.getD j (0, 0)))
        rw [norm_sub_rev (slpVal ℓ (E j))] at this
        change slpVal ℓ (E i) = slpVal ℓ (E j) at hij
        rw [hij] at e1
        linarith
      have := pow_le_pow_left₀ (norm_nonneg _) this 2
      nlinarith
    · intro hinj i j hi hj hij
      rw [hvlen] at hi hj
      have hne : slpVal ℓ (E ⟨i, hi⟩) ≠ slpVal ℓ (E ⟨j, hj⟩) :=
        fun h => hij (congrArg Fin.val (hinj h))
      have hsep := hsep_dist hne
      have e1 := herr ⟨i, hi⟩
      have e2 := herr ⟨j, hj⟩
      have tri : ‖slpVal ℓ (E ⟨i, hi⟩) - slpVal ℓ (E ⟨j, hj⟩)‖ ≤
          ‖slpVal ℓ (E ⟨i, hi⟩) - toC (valsSep.getD i (0, 0))‖ +
          ‖toC (valsSep.getD i (0, 0)) - toC (valsSep.getD j (0, 0))‖ +
          ‖toC (valsSep.getD j (0, 0)) - slpVal ℓ (E ⟨j, hj⟩)‖ := by
        calc _ = ‖(slpVal ℓ (E ⟨i, hi⟩) - toC (valsSep.getD i (0, 0))) +
              (toC (valsSep.getD i (0, 0)) - toC (valsSep.getD j (0, 0))) +
              (toC (valsSep.getD j (0, 0)) - slpVal ℓ (E ⟨j, hj⟩))‖ := by congr 1; ring
          _ ≤ _ := norm_add₃_le
      rw [norm_sub_rev (slpVal ℓ (E ⟨i, hi⟩)) (toC (valsSep.getD i (0, 0)))] at tri
      have h3 : 3 * u / 4 ≤ ‖toC (valsSep.getD i (0, 0)) - toC (valsSep.getD j (0, 0))‖ := by
        change u ≤ _ at hsep
        linarith
      rw [← Rat.cast_lt (K := ℝ), distSq_cast, hθ]
      have h5 := pow_le_pow_left₀ (by positivity) h3 2
      nlinarith
  have hstab' : ∀ π ∈ GalLab f ℓ, (EL.map fun Q => slpVal ℓ (Q.relabel π) : Multiset ℂ) =
      (EL.map (slpVal ℓ) : Multiset ℂ) := by
    intro π hπ
    have h := hstab π hπ
    rw [univ_val_map_eq_ofFn, univ_val_map_eq_ofFn] at h
    simpa [EL, List.map_ofFn, Function.comp_def] using h
  set cSym := (if symPrec ≤ precSep then pure cSep else labApproxP f a symPrec).run O
  have hcSym_eq : cSym = (labApproxP f a (max precSep symPrec)).run O := by
    dsimp only [cSym]
    split_ifs with hle
    · rw [max_eq_left hle]; rfl
    · have hlt : precSep ≤ symPrec := by omega
      rw [max_eq_right hlt]
  have hEL_len : EL.length = N := List.length_ofFn
  have herr_sym : ∀ Q ∈ EL,
      ‖toC (Q.evalApprox symPrec fun i => cSym.getD i (0, 0)) - slpVal ℓ Q‖ ≤
        ((2 : ℝ) ^ (Nat.size EL.length + (V + 2) * EL.length + 2))⁻¹ := by
    intro Q hQ
    rw [hcSym_eq, hEL_len]
    have herr_eq : errExp = depthB * (2 + V) + 1 := rfl
    exact evalApprox_err_of_bounds hO hg cExp degB depthB hcExp_s hcExp_2 Q
      (deg_mem_le_slpListDegMax hQ) (depth_mem_le_slpListDepthMax hQ) (hconst_all Q hQ)
      symPrec (max precSep symPrec) (Nat.size N + (V + 2) * N + 2) (le_max_right _ _)
      (by dsimp only [symPrec, errExp, V, cExp, degB, depthB]; omega)
  have hH := symPolySLPFastOfApproxP_spec hO hg cSym symPrec V EL hstab' hval_le herr_sym
  rw [show (EL.map fun Q => X - C (slpVal ℓ Q)).prod = ∏ j, (X - C (slpVal ℓ (E j))) by
    simp [EL, List.map_ofFn, List.prod_ofFn]] at hH
  have hrun : (labResFastP f a N E).run O =
      if (pairCheckFastP (sepK + 1) valsSep).run O = true then
        some ((symPolySLPFastOfApproxP cSym symPrec EL).run O, valsSep)
      else none := by
    dsimp only [labResFastP]
    rw [Prog.run_bind]
    rw [Prog.run_bind]
    rw [Prog.run_bind]
    by_cases hok : (pairCheckFastP (sepK + 1) valsSep).run O = true
    · rw [hok]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hle'
      · rw [Prog.run_bind, Prog.run_pure', Prog.run_bind, Prog.run_pure']
        apply congrArg some
        apply Prod.ext
        · dsimp only [cSym, cSep]
          split_ifs with hsp
          · congr 2
          · exact absurd (hle' : symPrec ≤ precSep) hsp
        · rfl
      · rw [Prog.run_bind, Prog.run_bind, Prog.run_pure']
        apply congrArg some
        apply Prod.ext
        · dsimp only [cSym, cSep]
          split_ifs with hsp
          · exact absurd (hsp : _) hle'
          · rfl
        · rfl
    · have hokf : (pairCheckFastP (sepK + 1) valsSep).run O = false := by
        cases h : (pairCheckFastP (sepK + 1) valsSep).run O <;> simp_all
      rw [hokf]
      simp only [Bool.not_false, ↓reduceIte, Prog.run_pure', Bool.false_eq_true]
  rw [hrun]
  by_cases hok : (pairCheckFastP (sepK + 1) valsSep).run O = true
  · have hinj := hcheck.1 hok
    simp only [hok, ↓reduceIte]
    refine ⟨by simp [hinj], fun H b hHb => ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hHb)
    refine ⟨hH, by simp [valsSep, EL], fun i j hij => ?_⟩
    have hne : slpVal ℓ (E i) ≠ slpVal ℓ (E j) := fun h => hij (hinj h)
    have hsep := hsep_dist hne
    have e1 := herr_sep i
    have hu : ((2 : ℝ) ^ (sepK + 3))⁻¹ = ((2 : ℝ) ^ sepK)⁻¹ / 8 := by
      rw [pow_add, mul_inv]; norm_num; ring
    rw [hu] at e1
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ sepK)⁻¹ := by positivity
    have := norm_sub_le_norm_sub_add_norm_sub (slpVal ℓ (E i)) (toC (valsSep.getD i (0, 0)))
      (slpVal ℓ (E j))
    rw [norm_sub_rev (slpVal ℓ (E i)) (toC (valsSep.getD i (0, 0)))] at this
    linarith
  · have hokf : (pairCheckFastP (sepK + 1) valsSep).run O = false := by
      cases h : (pairCheckFastP (sepK + 1) valsSep).run O <;> simp_all
    rw [hokf]
    simp only [Bool.false_eq_true, ↓reduceIte, true_iff, reduceCtorEq, false_imp_iff,
      implies_true, and_true]
    exact fun hinj => hok (hcheck.2 hinj)

theorem labResFastP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a N (E : Fin N → SLP f.natDegree),
      (∀ H b, (labResFastP f a N E).run O = some (H, b) → polySize H + approxListSize b ≤
          K * (f.natDegree + inSize f a + N + ∑ j, slpMeasure (E j) + 2) ^ K) ∧
        (labResFastP f a N E).cost O ≤
          K * (f.natDegree + inSize f a + N + ∑ j, slpMeasure (E j) + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := labApprox_cost hO hA
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨KA, hKA⟩ := hA
  let VB : ℕ → ℕ := fun X => (X + 2) * X
  let EB : ℕ → ℕ := fun X => X * (2 + VB X) + 1
  let KB : ℕ → ℕ := fun X => (VB X + 1) * (X * X)
  let PB : ℕ → ℕ := fun X => KB X + 3 + EB X + (X + (VB X + 2) * X + EB X + 2)
  let E' : ℕ → ℕ := fun X => (X + PB X) + matchExp (X + PB X) (X + PB X + 2) + 2
  let W : ℕ → ℕ := fun X => KA * (X + E' X + 2) ^ KA + 12
  let m : ℕ → ℕ := fun X => (X + W X + 2) * X
  let AV : ℕ → ℕ := fun X => 2 * (m X + 2 * PB X + 4) + 6
  let S1 : ℕ → ℕ := fun X => prodSize X 1 (m X) (PB X)
  let S2 : ℕ → ℕ := fun X => 1 + X * (m X + 2) + 2 * (X * PB X) + 4
  let G : ℕ → ℕ := fun X =>
    K₁ * (X + PB X + 2) ^ K₁ +
    (X + 1) * (K₀ * 3 ^ K₀) +
    X * X * (5 * (K₀ * (16 * AV X + 6) ^ K₀)) +
    K₁ * (X + PB X + 2) ^ K₁ +
    ((X + 1) * (K₀ * 3 ^ K₀) + X * (8 * (X + 1)) * (K₀ * (S1 X + 2) ^ K₀) +
      (X + 1) * (K₀ * (S2 X + 2) ^ K₀)) +
    ((X + 1) * (S2 X + 1) + 2 + (X * AV X + 1))
  have hVB : PolyB VB := polyB_mul (polyB_add polyB_id (polyB_const 2)) polyB_id
  have hEB : PolyB EB := polyB_add (polyB_mul polyB_id (polyB_add (polyB_const 2) hVB)) (polyB_const 1)
  have hKB : PolyB KB := polyB_mul (polyB_add hVB (polyB_const 1)) (polyB_mul polyB_id polyB_id)
  have hPB : PolyB PB := polyB_add (polyB_add (polyB_add hKB (polyB_const 3)) hEB)
    (polyB_add (polyB_add (polyB_add polyB_id (polyB_mul (polyB_add hVB (polyB_const 2)) polyB_id))
      hEB) (polyB_const 2))
  have hXP : PolyB fun X => X + PB X := polyB_add polyB_id hPB
  have hE' : PolyB E' := polyB_add (polyB_add hXP (polyB_comp (h := fun Y => matchExp Y (Y + 2))
    (g := fun X => X + PB X) polyB_matchExp hXP)) (polyB_const 2)
  have hW : PolyB W := polyB_add (polyB_mul (polyB_const KA)
    (polyB_pow (polyB_add (polyB_add polyB_id hE') (polyB_const 2)) KA)) (polyB_const 12)
  have hm : PolyB m := polyB_mul (polyB_add (polyB_add polyB_id hW) (polyB_const 2)) polyB_id
  have hAV : PolyB AV := polyB_add (polyB_mul (polyB_const 2) (polyB_add (polyB_add hm
    (polyB_mul (polyB_const 2) hPB)) (polyB_const 4))) (polyB_const 6)
  have hS1 : PolyB S1 := by
    have := polyB_mul (polyB_const 2) (polyB_add (polyB_add (polyB_add (polyB_add
      (polyB_add (polyB_const 1) (polyB_mul polyB_id (polyB_add hm (polyB_const 2)))) hm)
      (polyB_const 1)) (polyB_mul (polyB_const 2) (polyB_mul (polyB_mul (polyB_add polyB_id
        (polyB_const 1)) (polyB_const 1)) hPB))) (polyB_const 4))
    exact polyB_mono this fun X => le_rfl
  have hS2 : PolyB S2 := polyB_add (polyB_add (polyB_add (polyB_const 1) (polyB_mul polyB_id
    (polyB_add hm (polyB_const 2)))) (polyB_mul (polyB_const 2) (polyB_mul polyB_id hPB)))
    (polyB_const 4)
  have hG : PolyB G := by
    have pApprox := polyB_mul (polyB_const K₁) (polyB_pow (polyB_add hXP (polyB_const 2)) K₁)
    have pStep := polyB_mul (polyB_add polyB_id (polyB_const 1)) (polyB_const (K₀ * 3 ^ K₀))
    have pPair := polyB_mul (polyB_mul polyB_id polyB_id) (polyB_mul (polyB_const 5)
      (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add (polyB_mul (polyB_const 16) hAV)
        (polyB_const 6)) K₀)))
    have pProd := polyB_mul (polyB_mul polyB_id (polyB_mul (polyB_const 8)
      (polyB_add polyB_id (polyB_const 1)))) (polyB_mul (polyB_const K₀)
        (polyB_pow (polyB_add hS1 (polyB_const 2)) K₀))
    have pRound := polyB_mul (polyB_add polyB_id (polyB_const 1))
      (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add hS2 (polyB_const 2)) K₀))
    have pOut := polyB_add (polyB_add (polyB_mul (polyB_add polyB_id (polyB_const 1))
      (polyB_add hS2 (polyB_const 1))) (polyB_const 2))
      (polyB_add (polyB_mul polyB_id hAV) (polyB_const 1))
    exact polyB_add (polyB_add (polyB_add (polyB_add (polyB_add pApprox pStep) pPair) pApprox)
      (polyB_add (polyB_add pStep pProd) pRound)) pOut
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a N E => ?_⟩
  set X := f.natDegree + inSize f a + N + ∑ j, slpMeasure (E j)
  have hKX := hK X
  have hin : inSize f a ≤ X := by omega
  have hps : polySize f ≤ X := by unfold inSize at hin; omega
  have hNX : N ≤ X := by omega
  set EL := List.ofFn E
  have hsumL : (EL.map slpMeasure).sum = ∑ j, slpMeasure (E j) := by
    simp only [EL, List.map_ofFn, List.sum_ofFn]; rfl
  have hlenL : EL.length = N := List.length_ofFn
  have hmeas : (EL.map slpMeasure).sum ≤ X := by rw [hsumL]; omega
  have hcb_le : slpListConstBitsMax EL ≤ X := (slpListConstBitsMax_le_sum EL).trans hmeas
  have hdeg_le : slpListDegMax EL ≤ X := (slpListDegMax_le_sum EL).trans hmeas
  have hdep_le : slpListDepthMax EL ≤ X := (slpListDepthMax_le_sum EL).trans hmeas
  set cExp := max (polySize f + 1) (max 2 (slpListConstBitsMax EL))
  set degB := slpListDegMax EL
  set depthB := slpListDepthMax EL
  set V := cExp * degB
  set errExp := depthB * (2 + V) + 1
  set sepK := (V + 1) * (N * N)
  set precSep := sepK + 3 + errExp
  set symPrec := Nat.size N + (V + 2) * N + errExp + 2
  have hcExp_le : cExp ≤ X + 2 := by omega
  have hV_le : V ≤ VB X := by
    simp only [V, VB]; exact Nat.mul_le_mul hcExp_le hdeg_le
  have hE_le : errExp ≤ EB X := by
    simp only [errExp, EB]
    have := Nat.mul_le_mul hdep_le (by omega : 2 + V ≤ 2 + VB X)
    omega
  have hK_le : sepK ≤ KB X := by
    simp only [sepK, KB]
    have h1 : N * N ≤ X * X := Nat.mul_le_mul hNX hNX
    exact Nat.mul_le_mul (by omega) h1
  have hPrecSep_le : precSep ≤ PB X := by
    simp only [precSep, PB]; omega
  have hSymPrec_le : symPrec ≤ PB X := by
    have hszN : Nat.size N ≤ N := Nat.size_le.2 Nat.lt_two_pow_self
    have hmul : (V + 2) * N ≤ (VB X + 2) * X := Nat.mul_le_mul (by omega) hNX
    simp only [symPrec, PB]; omega
  have hw_bound : ∀ P_arg ≤ PB X, ∀ i,
      approxSize (((labApproxP f a P_arg).run O).getD i (0, 0)) ≤ W X := by
    intro P_arg hP_arg i
    set P' := matchPrec f a P_arg
    have hP' : P' ≤ E' X := by
      have h1 := matchPrec_le f a P_arg
      have h2 := matchExp_mono (n := inSize f a + P_arg) (n' := X + PB X)
        (T := inSize f a + P_arg + 2) (T' := X + PB X + 2) (by omega) (by omega)
      simp only [E']; omega
    have hcw : ∀ w ∈ (labApproxP f a P_arg).run O,
        approxSize w ≤ KA * (X + E' X + 2) ^ KA + 6 := by
      intro w hw
      rcases labApprox_mem hO hw with hw | rfl
      · have h1 : approxSize w ≤ approxListSize (ansRoots O f P') := approxSize_le_of_mem hw
        have h2 := hKA (.approxRoots f P')
        change approxListSize (ansRoots O f P') ≤ KA * (polySize f + P' + 2) ^ KA at h2
        have h3 : KA * (polySize f + P' + 2) ^ KA ≤ KA * (X + E' X + 2) ^ KA :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        omega
      · rw [approxSize_zero]; omega
    exact (approxSize_getD_le hcw i).trans (by simp only [W]; omega)
  set cSep := (labApproxP f a precSep).run O
  set valsSep := EL.map fun P => P.evalApprox precSep fun i => cSep.getD i (0, 0)
  have hySep : ∀ i, approxSize (cSep.getD i (0, 0)) ≤ W X := hw_bound precSep hPrecSep_le
  have hmemEL : ∀ Q ∈ EL, Q.size ≤ X ∧ Q.deg ≤ X := fun Q hQ => by
    have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := slpMeasure) hQ)
    have h2 : Q.size + Q.deg = slpMeasure Q := rfl
    omega
  have hD0_sep : 0 < 2 ^ precSep := by positivity
  have hvalSep : ∀ w ∈ valsSep, approxSize w ≤ AV X - 6 := by
    intro w hw
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hw
    have hs := cSmall_evalApprox Q precSep (fun i => cSep.getD i (0, 0)) (fun i => hySep i.1)
      (hmemEL Q hQ).1 (hmemEL Q hQ).2
    have h1 := ratSize_le_of_small hD0_sep (Nat.pow_le_pow_right (by norm_num) hPrecSep_le) hs.1
    have h2 := ratSize_le_of_small hD0_sep (Nat.pow_le_pow_right (by norm_num) hPrecSep_le) hs.2
    show approxSize (Q.evalApprox precSep fun i => cSep.getD i (0, 0)) ≤ _
    have hmX : m X = (X + W X + 2) * X := rfl
    unfold approxSize; simp only [AV]; omega
  have hvlen : valsSep.length = N := by simp [valsSep, EL]
  have hvsum : approxListSize valsSep ≤ X * AV X + 1 := by
    unfold approxListSize
    have := List.sum_le_length_nsmul (valsSep.map approxSize) (AV X - 6) fun d hd => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hd; exact hvalSep w hw
    rw [List.length_map, smul_eq_mul, hvlen] at this
    have e : N * (AV X - 6) ≤ X * AV X := Nat.mul_le_mul hNX (by omega)
    omega
  set cSym := (if symPrec ≤ precSep then pure cSep else labApproxP f a symPrec).run O
  have hcSym_W : ∀ i, approxSize (cSym.getD i (0, 0)) ≤ W X := by
    dsimp only [cSym]
    split_ifs
    · exact hySep
    · exact hw_bound symPrec hSymPrec_le
  have hsym_bounds := symPolySLPFastOfApproxP_cost hO hK₀ cSym symPrec EL
    (by rw [hlenL]; exact hNX) hmeas hcSym_W hSymPrec_le
  constructor
  · intro H b hHb
    have hrun : (labResFastP f a N E).run O =
        if (pairCheckFastP (sepK + 1) valsSep).run O = true then
          some ((symPolySLPFastOfApproxP cSym symPrec EL).run O, valsSep)
        else none := by
      dsimp only [labResFastP]
      rw [Prog.run_bind]
      rw [Prog.run_bind]
      rw [Prog.run_bind]
      by_cases hok : (pairCheckFastP (sepK + 1) valsSep).run O = true
      · rw [hok]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        split_ifs with hle'
        · rw [Prog.run_bind, Prog.run_pure', Prog.run_bind, Prog.run_pure']
          apply congrArg some
          apply Prod.ext
          · dsimp only [cSym, cSep]
            split_ifs with hsp
            · congr 2
            · exact absurd (hle' : symPrec ≤ precSep) hsp
          · rfl
        · rw [Prog.run_bind, Prog.run_bind, Prog.run_pure']
          apply congrArg some
          apply Prod.ext
          · dsimp only [cSym, cSep]
            split_ifs with hsp
            · exact absurd (hsp : _) hle'
            · rfl
          · rfl
      · have hokf : (pairCheckFastP (sepK + 1) valsSep).run O = false := by
          cases h : (pairCheckFastP (sepK + 1) valsSep).run O <;> simp_all
        rw [hokf]
        simp only [Bool.not_false, ↓reduceIte, Prog.run_pure', Bool.false_eq_true]
    rw [hrun] at hHb
    split_ifs at hHb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hHb)
    have h1 := hsym_bounds.1
    refine le_trans ?_ hKX
    dsimp only [G, S2, m] at *
    omega
  · have hc_lab1 : (labApproxP f a precSep).cost O ≤ K₁ * (X + PB X + 2) ^ K₁ :=
      (hK₁ f a precSep).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hc_st : (stepsLinP ((EL.map SLP.size).sum + 1)).cost O ≤ (X + 1) * (K₀ * 3 ^ K₀) := by
      refine (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ ?_)
      have : (EL.map SLP.size).sum ≤ (EL.map slpMeasure).sum :=
        List.sum_le_sum fun Q _ => by
          have h2 : Q.size + Q.deg = slpMeasure Q := rfl
          omega
      omega
    have hc_pair : (pairCheckFastP (sepK + 1) valsSep).cost O ≤
        X * X * (5 * (K₀ * (16 * AV X + 6) ^ K₀)) := by
      have hv : ∀ k, approxSize (valsSep.getD k (0, 0)) ≤ AV X := fun k =>
        (approxSize_getD_le hvalSep k).trans (by simp only [AV]; omega)
      refine (cost_pairCheckFastP hO hK₀ (sepK + 1) valsSep hv).trans ?_
      rw [hvlen]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hNX hNX)
    have hc_lab2 : (if symPrec ≤ precSep then pure cSep else labApproxP f a symPrec).cost O ≤
        K₁ * (X + PB X + 2) ^ K₁ := by
      split_ifs
      · simp
      · exact (hK₁ f a symPrec).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hc_sym : (symPolySLPFastOfApproxP cSym symPrec EL).cost O ≤
        (X + 1) * (K₀ * 3 ^ K₀) + X * (8 * (X + 1)) * (K₀ * (S1 X + 2) ^ K₀) +
          (X + 1) * (K₀ * (S2 X + 2) ^ K₀) := hsym_bounds.2
    dsimp only [labResFastP]
    rw [Prog.cost_bind]
    rw [Prog.cost_bind]
    rw [Prog.cost_bind]
    refine (Nat.add_le_add hc_lab1 (Nat.add_le_add hc_st (Nat.add_le_add hc_pair
      (?_ : _ ≤ K₁ * (X + PB X + 2) ^ K₁ + ((X + 1) * (K₀ * 3 ^ K₀) +
        X * (8 * (X + 1)) * (K₀ * (S1 X + 2) ^ K₀) + (X + 1) * (K₀ * (S2 X + 2) ^ K₀)))))).trans
      (le_trans ?_ hKX)
    · by_cases hok : (pairCheckFastP (sepK + 1) valsSep).run O = true
      · rw [hok]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        split_ifs with hle'
        · rw [Prog.cost_bind, Prog.cost_pure', Prog.run_pure', zero_add, Prog.cost_bind,
            Prog.cost_pure', add_zero]
          have hsym_c : (symPolySLPFastOfApproxP cSep symPrec EL).cost O =
              (symPolySLPFastOfApproxP cSym symPrec EL).cost O := by
            congr 2; dsimp only [cSym]; split_ifs with hsp
            · exact (Prog.run_pure' O cSep).symm
            · exact absurd (hle' : symPrec ≤ precSep) hsp
          change (symPolySLPFastOfApproxP cSep symPrec EL).cost O ≤ _
          rw [hsym_c]; omega
        · rw [Prog.cost_bind, Prog.cost_bind, Prog.cost_pure', add_zero]
          have hle_neg : ¬ symPrec ≤ precSep := hle'
          have hc_l : (labApproxP f a symPrec).cost O ≤ K₁ * (X + PB X + 2) ^ K₁ := by
            simpa only [hle_neg, ↓reduceIte] using hc_lab2
          have hsym_c : (symPolySLPFastOfApproxP ((labApproxP f a symPrec).run O) symPrec EL).cost O =
              (symPolySLPFastOfApproxP cSym symPrec EL).cost O := by
            congr 2; dsimp only [cSym]; split_ifs; rfl
          change (labApproxP f a symPrec).cost O +
            (symPolySLPFastOfApproxP ((labApproxP f a symPrec).run O) symPrec EL).cost O ≤ _
          rw [hsym_c]; omega
      · have hokf : (pairCheckFastP (sepK + 1) valsSep).run O = false := by
          cases h : (pairCheckFastP (sepK + 1) valsSep).run O <;> simp_all
        rw [hokf]
        simp only [Bool.not_false, ↓reduceIte, Prog.cost_pure', Nat.zero_le]
    · simp only [G]; omega

/-- Separation exponent for injective tuple linear forms `θ_{c, x}` on `N` tuples. -/
def tKFast (f : ℤ[X]) (t N c : ℕ) : ℕ :=
  (tV f t c + 1) * (N * N) + 1

/-- Tight error exponent for `tupleSLP c x`. -/
def tErrExp (f : ℤ[X]) (t c : ℕ) : ℕ :=
  let cExp := max (polySize f + 1) (max 2 (t * bitLen (c : ℤ) + 2))
  (4 * t + 1) * (2 + cExp * (t + 2)) + 1

/-- Precision of approximate tuple values for `injCheckFastP` and `blockFastP`. -/
def tPFast (f : ℤ[X]) (t N c : ℕ) : ℕ :=
  tKFast f t N c + 2 + tErrExp f t c

/-- Precision for rounding the tuple resolvent polynomial in `orbitsWithValsFastP`. -/
def tSymPrec (f : ℤ[X]) (t N c : ℕ) : ℕ :=
  Nat.size N + (tV f t c + 2) * N + tErrExp f t c + 2

theorem tKFast_le_of (f : ℤ[X]) (t N c Y : ℕ) (hN : N ≤ Y) (hps : polySize f ≤ Y) (hc : c ≤ Y)
    (ht : t ≤ Y) :
    tKFast f t N c ≤ (Y * (Y + 1) + Y + Y + 1) * (Y * Y) + 1 := by
  have hbc : bitLen (c : ℤ) ≤ Y + 1 := (bitLen_nat_le c).trans (by omega)
  have hV : tV f t c ≤ Y * (Y + 1) + Y + Y := by
    simp only [tV]
    have : t * bitLen (c : ℤ) ≤ Y * (Y + 1) := Nat.mul_le_mul ht hbc
    omega
  simp only [tKFast]
  have hNN : N * N ≤ Y * Y := Nat.mul_le_mul hN hN
  have := Nat.mul_le_mul (by omega : tV f t c + 1 ≤ Y * (Y + 1) + Y + Y + 1) hNN
  omega

theorem tErrExp_le_of (f : ℤ[X]) (t c Y : ℕ) (hps : polySize f ≤ Y) (hc : c ≤ Y) (ht : t ≤ Y) :
    tErrExp f t c ≤ (4 * Y + 1) * (2 + (Y * (Y + 1) + 2) * (Y + 2)) + 1 := by
  have hbc : bitLen (c : ℤ) ≤ Y + 1 := (bitLen_nat_le c).trans (by omega)
  have htb : t * bitLen (c : ℤ) + 2 ≤ Y * (Y + 1) + 2 := by
    have := Nat.mul_le_mul ht hbc
    omega
  have hY : Y ≤ Y * (Y + 1) := Nat.le_mul_of_pos_right Y (Nat.succ_pos Y)
  have hcExp : max (polySize f + 1) (max 2 (t * bitLen (c : ℤ) + 2)) ≤ Y * (Y + 1) + 2 := by
    omega
  simp only [tErrExp]
  gcongr

private lemma const_mem_linGates {n : ℕ} : ∀ (ts : List (ℤ × Fin n)) (k : ℕ) (z : ℤ),
    SLPGate.const z ∈ linGates ts k → ∃ p ∈ ts, z = p.1
  | [], _, _, h => by simp [linGates] at h
  | (a, v) :: ts, k, z, h => by
    simp only [linGates, List.mem_cons, SLPGate.const.injEq] at h
    rcases h with rfl | h | h | h | h
    · exact ⟨(z, v), List.mem_cons_self, rfl⟩
    · cases h
    · cases h
    · cases h
    · obtain ⟨p, hp, rfl⟩ := const_mem_linGates ts (k + 1) z h
      exact ⟨p, List.mem_cons_of_mem _ hp, rfl⟩

theorem const_mem_tupleSLP {n t : ℕ} (c : ℕ) (x : Fin t ↪ Fin n) (z : ℤ)
    (hz : SLPGate.const z ∈ (tupleSLP c x).gates) :
    bitLen z ≤ t * bitLen (c : ℤ) + 2 := by
  simp only [tupleSLP, linSLP, List.mem_cons, SLPGate.const.injEq] at hz
  rcases hz with rfl | hz'
  · simp [bitLen]
  · obtain ⟨p, hp, rfl⟩ := const_mem_linGates _ 0 z hz'
    rw [List.mem_ofFn] at hp
    obtain ⟨i, rfl⟩ := hp
    have h1 := bitLen_pow_le (c : ℤ) i
    have h2 : (i : ℕ) * bitLen (c : ℤ) ≤ t * bitLen (c : ℤ) := Nat.mul_le_mul_right _ i.2.le
    dsimp only at *
    omega

theorem depth_tupleSLP_le {n t : ℕ} (c : ℕ) (x : Fin t ↪ Fin n) :
    (tupleSLP c x).depth ≤ 4 * t + 1 := by
  refine (depth_le_length (tupleSLP c x)).trans ?_
  simp only [tupleSLP, linSLP, List.length_cons, length_linGates, List.length_ofFn]
  omega

theorem tuple_sep_fast {f : ℤ[X]} (hm : f.Monic) (ℓ : Labelling f) {t c : ℕ} (hc : 1 ≤ c)
    (hinj : Function.Injective fun x : Fin t ↪ Fin f.natDegree => exprVal ℓ (tupleExpr c x))
    {x y : Fin t ↪ Fin f.natDegree} (hxy : x ≠ y) :
    2 * ((2 : ℝ) ^ tKFast f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c)⁻¹ ≤
      ‖exprVal ℓ (tupleExpr c x) - exprVal ℓ (tupleExpr c y)‖ := by
  classical
  set N := Fintype.card (Fin t ↪ Fin f.natDegree)
  let Lf := rootField (fQ f) ℂ
  let Eset : Finset ℂ := Finset.univ.image fun z : Fin t ↪ Fin f.natDegree => exprVal ℓ (tupleExpr c z)
  have hEL : ∀ e ∈ Eset, e ∈ Lf := by
    intro e he
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 he
    exact exprVal_mem_rootField ℓ (tupleExpr c z)
  have hcc : ConjClosed Eset := by
    rw [conjClosed_iff_galStable Lf hEL]
    intro σ w hw
    obtain ⟨z, -, hz⟩ := Finset.mem_image.1 hw
    have hwz : w = MvPolynomial.aeval (labL ℓ) (tupleExpr c z) := by
      apply Subtype.ext; rw [coe_aeval_labL]; exact hz.symm
    rw [hwz, algEquiv_aeval_labL, coe_aeval_labL,
      tupleExpr_equivariant ℓ t c _ (permOfAut_mem (fQ f) ℂ ℓ σ) z]
    exact Finset.mem_image.2 ⟨tupleAct (permOfAut (fQ f) ℂ ℓ σ) z, Finset.mem_univ _, rfl⟩
  have hint : ∀ e ∈ Eset, IsIntegral ℤ e := by
    intro e he
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 he
    exact isIntegral_exprVal hm ℓ (tupleExpr c z)
  have hB1 : (1 : ℝ) ≤ 2 ^ tV f t c := one_le_pow₀ (by norm_num)
  have hEB : ∀ e ∈ Eset, ‖e‖ ≤ 2 ^ tV f t c := by
    intro e he
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 he
    exact norm_tupleVal_le hm ℓ c hc z
  have hcard : Eset.card ≤ N := (Finset.card_image_le).trans (by simp [N])
  have hne : exprVal ℓ (tupleExpr c x) ≠ exprVal ℓ (tupleExpr c y) := fun h => hxy (hinj h)
  have hsep := separation_of_card_le hcc hint hB1 hEB hcard
    (Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩)
    (Finset.mem_image.2 ⟨y, Finset.mem_univ _, rfl⟩) hne
  have hpow : ((2 * (2 : ℝ) ^ tV f t c) ^ (N ^ 2))⁻¹ =
      2 * ((2 : ℝ) ^ tKFast f t N c)⁻¹ := by
    have h1 : (2 * (2 : ℝ) ^ tV f t c) ^ (N ^ 2) = 2 ^ ((tV f t c + 1) * (N * N)) := by
      rw [← pow_succ', ← pow_mul]; congr 1; ring
    rw [h1]
    have h2 : (2 : ℝ) ^ tKFast f t N c = 2 ^ ((tV f t c + 1) * (N * N)) * 2 := by
      simp only [tKFast, pow_succ]
    rw [h2, mul_inv]
    field_simp
  rwa [hpow] at hsep

theorem tupleVal_err_fast {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {t : ℕ} (c : ℕ) (x : Fin t ↪ Fin f.natDegree) (p q_approx K_target : ℕ)
    (hpq : p ≤ q_approx) (hp : K_target + tErrExp f t c ≤ p) :
    ‖toC ((tupleSLP c x).evalApprox p fun i => ((labApproxP f a q_approx).run O).getD i (0, 0)) -
      exprVal ℓ (tupleExpr c x)‖ ≤ ((2 : ℝ) ^ K_target)⁻¹ := by
  set cExp := max (polySize f + 1) (max 2 (t * bitLen (c : ℤ) + 2))
  have hcExp_s : polySize f + 1 ≤ cExp := le_max_left _ _
  have hcExp_2 : 2 ≤ cExp := le_trans (le_max_left _ _) (le_max_right _ _)
  have hconst : ∀ z, SLPGate.const z ∈ (tupleSLP c x).gates → ‖(z : ℂ)‖ ≤ 2 ^ cExp := by
    intro z hz
    have hb := const_mem_tupleSLP c x z hz
    have hb' : bitLen z ≤ cExp := hb.trans (le_trans (le_max_right _ _) (le_max_right _ _))
    rw [Complex.norm_intCast]
    exact (abs_int_le_two_pow_bitLen z).trans (pow_le_pow_right₀ (by norm_num) hb')
  have h := evalApprox_err_of_bounds hO hg cExp (t + 2) (4 * t + 1) hcExp_s hcExp_2 (tupleSLP c x)
    (deg_tupleSLP_le c x) (depth_tupleSLP_le c x) hconst p q_approx K_target hpq hp
  rw [← slpVal_tupleSLP ℓ c x]
  exact h

/-- Proximity check `∃ r ∈ rs, distSq r v ≤ (1 / 4) ^ K` using a `32`-bit dyadic pre-filter
and `gtTwoNegPow`.

Uncharged local steps: `roundFloor32C`, short-circuit Boolean check, and `gtTwoNegPow`. -/
def closeFastP (K : ℕ) (v : ℚ × ℚ) (rs : List (ℚ × ℚ)) : GProg Bool :=
  let v32 := roundFloor32C v
  rs.foldlM (fun b r =>
    if b then pure true
    else if 16 ≤ K && gtTwoNegPow (distSq (roundFloor32C r) v32) 28 then pure false
    else do
      let d ← distSqP r v
      pure (!gtTwoNegPow d (2 * K))) false

theorem run_closeFastP {O : GOracle} (hO : Level0Spec O) (K : ℕ) (v : ℚ × ℚ)
    (rs : List (ℚ × ℚ)) :
    (closeFastP K v rs).run O = true ↔ ∃ r ∈ rs, distSq r v ≤ (1 / 4 : ℚ) ^ K := by
  have hpow : (1 / 4 : ℚ) ^ K = (1 / 2 : ℚ) ^ (2 * K) := by
    rw [show (1 / 4 : ℚ) = (1 / 2 : ℚ) ^ 2 by norm_num, ← pow_mul]
  have hle_iff : ∀ d : ℚ, (!gtTwoNegPow d (2 * K)) = true ↔ d ≤ (1 / 4 : ℚ) ^ K := by
    intro d
    rw [Bool.not_eq_true', ← not_iff_not]
    simp only [Bool.not_eq_false, gtTwoNegPow_iff, not_le, hpow]
  let step := fun (b : Bool) (r : ℚ × ℚ) =>
    if b then true else decide (distSq r v ≤ (1 / 4 : ℚ) ^ K)
  have htrue : ∀ l : List (ℚ × ℚ), l.foldl step true = true := by
    intro l
    induction l with
    | nil => rfl
    | cons r l ih => simpa [step] using ih
  have hkey : ∀ (l : List (ℚ × ℚ)) (b : Bool),
      l.foldl step b = true ↔ b = true ∨ ∃ r ∈ l, distSq r v ≤ (1 / 4 : ℚ) ^ K := by
    intro l
    induction l with
    | nil => intro b; simp
    | cons r l ih =>
      intro b
      rw [List.foldl_cons]
      cases b with
      | true =>
        change l.foldl step true = true ↔ _
        rw [htrue]
        simp
      | false =>
        by_cases hd : distSq r v ≤ (1 / 4 : ℚ) ^ K
        · have hs : step false r = true := by
            simp only [step, Bool.false_eq_true, ↓reduceIte, hd, decide_true]
          change l.foldl step (step false r) = true ↔ _
          rw [hs, htrue]
          simp only [true_iff]
          right
          exact ⟨r, List.mem_cons_self, hd⟩
        · have hs : step false r = false := by
            simp only [step, Bool.false_eq_true, ↓reduceIte, hd, decide_false]
          change l.foldl step (step false r) = true ↔ _
          rw [hs, ih false]
          simp only [Bool.false_eq_true, false_or, List.mem_cons, exists_eq_or_imp, hd]
  rw [closeFastP, run_foldlM]
  have hfn : (fun b r => (if b then pure true
      else if 16 ≤ K && gtTwoNegPow (distSq (roundFloor32C r) (roundFloor32C v)) 28 then pure false
      else do
        let d ← distSqP r v
        pure (!gtTwoNegPow d (2 * K))).run O) = step := by
    funext b r
    cases b with
    | true => simp [step]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, step]
      by_cases hpre : 16 ≤ K ∧ gtTwoNegPow (distSq (roundFloor32C r) (roundFloor32C v)) 28 = true
      · have hpre_b : (decide (16 ≤ K) &&
            gtTwoNegPow (distSq (roundFloor32C r) (roundFloor32C v)) 28) = true :=
          (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hpre.1, hpre.2⟩
        simp only [hpre_b, ↓reduceIte, Prog.run_pure']
        have hgt := distSq_gt_of_roundFloor32 hpre.1 hpre.2
        rw [decide_eq_false (not_le.2 hgt)]
      · have hpre_b : (decide (16 ≤ K) &&
            gtTwoNegPow (distSq (roundFloor32C r) (roundFloor32C v)) 28) = false := by
          rw [Bool.and_eq_false_iff]
          rcases not_and_or.1 hpre with h1 | h2
          · exact Or.inl (decide_eq_false h1)
          · exact Or.inr (Bool.eq_false_iff.2 h2)
        simp only [hpre_b, Bool.false_eq_true, ↓reduceIte, Prog.run_bind, run_distSqP hO,
          Prog.run_pure']
        rw [Bool.eq_iff_iff, hle_iff, decide_eq_true_eq]
  rw [hfn, hkey]
  simp

theorem cost_closeFastP {O : GOracle} {K₀ : ℕ} (hO : Level0Spec O)
    (hK₀ : ∀ q : Query, O.cost q ≤ K₀ * (q.size + 2) ^ K₀) (K : ℕ) (v : ℚ × ℚ)
    (rs : List (ℚ × ℚ)) {A : ℕ} (hr : ∀ r ∈ rs, approxSize r ≤ A) (hv : approxSize v ≤ A) :
    (closeFastP K v rs).cost O ≤ (rs.length * 5) * (K₀ * (16 * A + 6) ^ K₀) := by
  rw [closeFastP]
  refine (Prog.cost_foldlM_le (c := 5 * (K₀ * (16 * A + 6) ^ K₀)) O _ _ false
    fun b r hr' => ?_).trans (by ring_nf; exact le_rfl)
  cases b with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · simp
    · simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
      refine (cost_le_of_allQ_size O hK₀ _ (S := 16 * A + 4)
        (allQ_mono O (P' := fun q => q.size ≤ 16 * A + 4) (fun q hq => by
          have := hr r hr'
          omega) _ (allQ_distSqP hO r v))).trans ?_
      rw [queries_distSqP]

/-- Block of tuples attached to a factor `h`, using `closeFastP`.

Uncharged local steps: `Ωl.zip vals`, filter and projection (`O(N)` list cells). -/
def blockFastP {t n : ℕ} (K P : ℕ) (Ωl : List (Fin t ↪ Fin n)) (vals : List (ℚ × ℚ))
    (h : ℤ[X]) : GProg (List (Fin t ↪ Fin n)) := do
  let rs ← approxP h P
  let flags ← (Ωl.zip vals).mapM fun p => do
    let b ← closeFastP K p.2 rs
    pure (p.1, b)
  pure ((flags.filter (·.2)).map (·.1))

theorem mem_run_blockFastP {O : GOracle} (hO : Level0Spec O) {t n : ℕ} (K P : ℕ)
    (Ωl : List (Fin t ↪ Fin n)) (g : (Fin t ↪ Fin n) → ℚ × ℚ) (h : ℤ[X])
    (y : Fin t ↪ Fin n) :
    y ∈ (blockFastP K P Ωl (Ωl.map g) h).run O ↔
      y ∈ Ωl ∧ ∃ r ∈ ansRoots O h P, distSq r (g y) ≤ (1 / 4 : ℚ) ^ K := by
  simp only [blockFastP, Prog.run_bind, Prog.run_mapM, Prog.run_pure', zip_map_self, List.map_map]
  change y ∈ ((List.map (fun x => (x, (closeFastP K (g x) (ansRoots O h P)).run O)) Ωl).filter
    (·.2)).map (·.1) ↔ _
  rw [← run_closeFastP hO K (g y)]
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨y', b⟩, ⟨⟨x, hx, hxe⟩, hb⟩, rfl⟩
    simp only [Prod.mk.injEq] at hxe
    obtain ⟨rfl, rfl⟩ := hxe
    exact ⟨hx, hb⟩
  · rintro ⟨hy, hc⟩
    exact ⟨(y, true), ⟨⟨y, hy, by rw [hc]⟩, rfl⟩, rfl⟩

theorem length_run_blockFastP_le {O : GOracle} {t n : ℕ} (K P : ℕ)
    (Ωl : List (Fin t ↪ Fin n)) (vals : List (ℚ × ℚ)) (h : ℤ[X]) :
    ((blockFastP K P Ωl vals h).run O).length ≤ Ωl.length := by
  simp only [blockFastP, Prog.run_bind, Prog.run_mapM, Prog.run_pure', List.length_map]
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_map, List.length_zip]
  exact min_le_left _ _

/-- Injectivity check for tuple linear constant `c`, returning `(cApprox, vals)` on success.

Uncharged local steps: building `tupleSLP c` (`O(N t)` gates) and evaluating `evalApprox` across
`E` (charged via `stepsLinP`). -/
def injCheckFastP (f : ℤ[X]) (a : List (ℚ × ℚ)) (t c : ℕ) :
    GProg (Option (List (ℚ × ℚ) × List (ℚ × ℚ))) := do
  let Ωl := tupleList t f.natDegree
  let N := Ωl.length
  let K := tKFast f t N c
  let P := tPFast f t N c
  let E := Ωl.map (tupleSLP c)
  let cApprox ← labApproxP f a P
  stepsLinP ((E.map SLP.size).sum + 1)
  let vals := E.map fun Q => Q.evalApprox P fun i => cApprox.getD i (0, 0)
  let ok ← pairCheckFastP K vals
  pure (if ok then some (cApprox, vals) else none)

theorem injCheckFastP_spec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (t c : ℕ) (hc : 1 ≤ c) :
    ((injCheckFastP f a t c).run O).isSome = true ↔
      Function.Injective fun x : Fin t ↪ Fin f.natDegree => exprVal ℓ (tupleExpr c x) := by
  classical
  have ⟨hm, _, _, _⟩ := hg
  set N := Fintype.card (Fin t ↪ Fin f.natDegree)
  set Ωl := tupleList t f.natDegree
  have hnd : Ωl.Nodup := nodup_tupleList _ _
  have hlen : Ωl.length = N := length_tupleList _ _
  set K := tKFast f t N c
  set P := tPFast f t N c
  set v : (Fin t ↪ Fin f.natDegree) → ℂ := fun x => exprVal ℓ (tupleExpr c x)
  set cApprox := (labApproxP f a P).run O
  set vals := Ωl.map fun x => (tupleSLP c x).evalApprox P fun i => cApprox.getD i (0, 0)
  have hrun : ((injCheckFastP f a t c).run O).isSome =
      (pairCheckFastP K vals).run O := by
    dsimp only [injCheckFastP]
    rw [Prog.run_bind]
    rw [Prog.run_bind]
    rw [Prog.run_bind]
    rw [Prog.run_pure']
    have hlen' : (tupleList t f.natDegree).length = N := length_tupleList _ _
    rw [hlen']
    have hmap : List.map (fun Q => Q.evalApprox P fun i => cApprox.getD i (0, 0))
        ((tupleList t f.natDegree).map (tupleSLP c)) = vals := by
      rw [List.map_map]; rfl
    rw [hmap]
    cases (pairCheckFastP K vals).run O <;> simp
  rw [hrun, run_pairCheckFastP hO]
  have hvlen : vals.length = N := by simp [vals, hlen]
  have hε : ∀ i (hi : i < N), ‖toC (vals.getD i (0, 0)) - v (Ωl[i]'(by omega))‖ ≤
      ((2 : ℝ) ^ K)⁻¹ / 4 := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem_map]
    have herr := tupleVal_err_fast hO hg c (Ωl[i]'(by omega)) P P (K + 2) le_rfl
      (by simp only [P, tPFast]; omega)
    refine herr.trans (le_of_eq ?_)
    rw [pow_add, mul_inv]; norm_num; ring
  have hθ : (((1 / 4 : ℚ) ^ K : ℚ) : ℝ) = (((2 : ℝ) ^ K)⁻¹) ^ 2 := by
    push_cast; rw [inv_pow, ← pow_mul, mul_comm, pow_mul]; norm_num; rw [one_div, inv_pow]
  constructor
  · intro hok x y hxy
    by_contra hne
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (show x ∈ Ωl from mem_tupleList x)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 (show y ∈ Ωl from mem_tupleList y)
    have hij : i ≠ j := fun h => hne (by subst h; rfl)
    have h1 := hok i j (by omega) (by omega) hij
    rw [← Rat.cast_lt (K := ℝ), distSq_cast, hθ] at h1
    have e1 := hε i (by omega)
    have e2 := hε j (by omega)
    have hv : v Ωl[i] = v Ωl[j] := hxy
    have : ‖toC (vals.getD i (0, 0)) - toC (vals.getD j (0, 0))‖ ≤ ((2 : ℝ) ^ K)⁻¹ / 2 := by
      have := norm_sub_le_norm_sub_add_norm_sub (toC (vals.getD i (0, 0))) (v Ωl[j])
        (toC (vals.getD j (0, 0)))
      rw [norm_sub_rev (v Ωl[j])] at this
      rw [hv] at e1
      linarith
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ K)⁻¹ := by positivity
    have := pow_le_pow_left₀ (norm_nonneg _) this 2
    nlinarith
  · intro hinj i j hi hj hij
    rw [hvlen] at hi hj
    set x := Ωl[i]'(by omega)
    set y := Ωl[j]'(by omega)
    have hxy : x ≠ y := fun h => hij ((List.Nodup.getElem_inj_iff hnd).1 h)
    have hsep := tuple_sep_fast hm ℓ hc hinj hxy
    have e1 := hε i hi
    have e2 := hε j hj
    have h3 : 3 * ((2 : ℝ) ^ K)⁻¹ / 2 ≤ ‖toC (vals.getD i (0, 0)) - toC (vals.getD j (0, 0))‖ := by
      have tri : ‖v x - v y‖ ≤ ‖v x - toC (vals.getD i (0, 0))‖ +
          ‖toC (vals.getD i (0, 0)) - toC (vals.getD j (0, 0))‖ +
          ‖toC (vals.getD j (0, 0)) - v y‖ := by
        calc ‖v x - v y‖ = ‖(v x - toC (vals.getD i (0, 0))) +
              (toC (vals.getD i (0, 0)) - toC (vals.getD j (0, 0))) +
              (toC (vals.getD j (0, 0)) - v y)‖ := by congr 1; ring
          _ ≤ _ := norm_add₃_le
      rw [norm_sub_rev (v x) (toC (vals.getD i (0, 0)))] at tri
      change 2 * ((2 : ℝ) ^ K)⁻¹ ≤ ‖v x - v y‖ at hsep
      linarith
    rw [← Rat.cast_lt (K := ℝ), distSq_cast, hθ]
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ K)⁻¹ := by positivity
    have h5 := pow_le_pow_left₀ (by positivity) h3 2
    have hsq : (((2 : ℝ) ^ K)⁻¹) ^ 2 < (3 * ((2 : ℝ) ^ K)⁻¹ / 2) ^ 2 := by nlinarith only [hpos]
    exact lt_of_lt_of_le hsq h5

/-- Compute tuple orbits from separating constant `c` and precomputed `(cApprox, valsSep)`.

Uncharged local steps: building `tupleSLP c` (`O(N t)` gates) and those of
`symPolySLPFastOfApproxP`, `factorQP`, and `blockFastP`. -/
def orbitsWithValsFastP (f : ℤ[X]) (a : List (ℚ × ℚ)) (t c : ℕ)
    (cApprox valsSep : List (ℚ × ℚ)) : GProg (List (List (Fin t ↪ Fin f.natDegree))) := do
  let Ωl := tupleList t f.natDegree
  let N := Ωl.length
  let K := tKFast f t N c
  let P := tPFast f t N c
  let Psym := tSymPrec f t N c
  let E := Ωl.map (tupleSLP c)
  let cSym ← if Psym ≤ P then pure cApprox else labApproxP f a Psym
  let R ← symPolySLPFastOfApproxP cSym Psym E
  let F ← factorQP R
  F.mapM (blockFastP K (K + 2) Ωl valsSep)

theorem mem_blockFast_iff {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {t c : ℕ} (hc : 1 ≤ c)
    (hinj : Function.Injective fun x : Fin t ↪ Fin f.natDegree => exprVal ℓ (tupleExpr c x))
    {h : ℤ[X]} (hmon : h.Monic) (hirr : Irreducible h)
    (hroots : ∀ z : ℂ, aeval z h = 0 → ∃ x : Fin t ↪ Fin f.natDegree, z = exprVal ℓ (tupleExpr c x))
    (y : Fin t ↪ Fin f.natDegree) :
    let N := Fintype.card (Fin t ↪ Fin f.natDegree)
    let K := tKFast f t N c
    let P := tPFast f t N c
    let cApprox := (labApproxP f a P).run O
    let v_y := (tupleSLP c y).evalApprox P fun i => cApprox.getD i (0, 0)
    (∃ r ∈ ansRoots O h (K + 2), distSq r v_y ≤ (1 / 4 : ℚ) ^ K) ↔
      aeval (exprVal ℓ (tupleExpr c y)) h = 0 := by
  have ⟨hm, _, _, _⟩ := hg
  set N := Fintype.card (Fin t ↪ Fin f.natDegree)
  set K := tKFast f t N c
  set P := tPFast f t N c
  set u : ℝ := ((2 : ℝ) ^ K)⁻¹
  have hu : 0 < u := by positivity
  set v : (Fin t ↪ Fin f.natDegree) → ℂ := fun x => exprVal ℓ (tupleExpr c x)
  set cApprox := (labApproxP f a P).run O
  set tupValFast := fun z : Fin t ↪ Fin f.natDegree =>
    (tupleSLP c z).evalApprox P fun i => cApprox.getD i (0, 0)
  have hε : ∀ z, ‖toC (tupValFast z) - v z‖ ≤ u / 4 := fun z => by
    have h1 := tupleVal_err_fast hO hg c z P P (K + 2) le_rfl (by simp only [P, tPFast]; omega)
    refine h1.trans (le_of_eq ?_)
    simp only [u]; rw [pow_add, mul_inv]; norm_num; ring
  have hsepQ : (fQ h).Separable := (irreducible_map_rat hmon.isPrimitive hirr).separable
  set rs := ansRoots O h (K + 2)
  obtain ⟨e, he⟩ : ∃ e : Fin rs.length ≃ (fQ h).rootSet ℂ,
      ∀ i, ‖toC (rs.get i) - e i‖ < (2 : ℝ) ^ (-((K + 2 : ℕ) : ℤ)) := hO.pan h (K + 2) hmon hsepQ
  have h2 : (2 : ℝ) ^ (-((K + 2 : ℕ) : ℤ)) = u / 4 := by
    rw [zpow_neg, zpow_natCast, pow_add, mul_inv]; ring
  constructor
  · rintro ⟨r, hr, hd⟩
    obtain ⟨i, rfl⟩ := List.get_of_mem hr
    have hei := he i
    rw [h2] at hei
    have hρ := (e i).2
    rw [mem_rootSet] at hρ
    have hρh : aeval (e i : ℂ) h = 0 := by rw [← aeval_fQ]; exact hρ.2
    obtain ⟨x, hx⟩ := hroots _ hρh
    rw [← Rat.cast_le (K := ℝ), distSq_cast, quarter_pow_cast] at hd
    have hd' : ‖toC (rs.get i) - toC (tupValFast y)‖ ≤ u := by
      by_contra hlt
      push Not at hlt
      have := pow_lt_pow_left₀ hlt hu.le two_ne_zero
      linarith
    have hxy : x = y := by
      by_contra hne
      have hs := tuple_sep_fast hm ℓ hc hinj hne
      change 2 * u ≤ ‖v x - v y‖ at hs
      have tri : ‖v x - v y‖ ≤ ‖v x - toC (rs.get i)‖ +
          ‖toC (rs.get i) - toC (tupValFast y)‖ + ‖toC (tupValFast y) - v y‖ := by
        calc ‖v x - v y‖ = ‖(v x - toC (rs.get i)) +
              (toC (rs.get i) - toC (tupValFast y)) + (toC (tupValFast y) - v y)‖ := by
              congr 1; ring
          _ ≤ _ := norm_add₃_le
      have e1 : ‖v x - toC (rs.get i)‖ < u / 4 := by
        rw [norm_sub_rev]
        show ‖toC (rs.get i) - exprVal ℓ (tupleExpr c x)‖ < u / 4
        rw [← hx]; exact hei
      have e2 := hε y
      linarith
    rw [← hxy]
    show aeval (exprVal ℓ (tupleExpr c x)) h = 0
    rw [← hx]
    exact hρh
  · intro hy
    have hmem : v y ∈ (fQ h).rootSet ℂ :=
      (mem_rootSet).2 ⟨(hmon.map _).ne_zero, by rw [aeval_fQ]; exact hy⟩
    set i := e.symm ⟨v y, hmem⟩
    refine ⟨rs.get i, List.get_mem _ _, ?_⟩
    have hei := he i
    rw [h2] at hei
    have hei' : ‖toC (rs.get i) - v y‖ < u / 4 := by
      have : (e i : ℂ) = v y := by simp [i]
      rwa [this] at hei
    have hd : ‖toC (rs.get i) - toC (tupValFast y)‖ ≤ u / 2 := by
      have := norm_sub_le_norm_sub_add_norm_sub (toC (rs.get i)) (v y) (toC (tupValFast y))
      rw [norm_sub_rev (v y)] at this
      linarith [hε y]
    rw [← Rat.cast_le (K := ℝ), distSq_cast, quarter_pow_cast]
    have := pow_le_pow_left₀ (norm_nonneg _) hd 2
    nlinarith

theorem orbitsWithValsFastP_spec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {t c : ℕ} (hc : 1 ≤ c)
    (hinj : Function.Injective fun x : Fin t ↪ Fin f.natDegree => exprVal ℓ (tupleExpr c x)) :
    let N := Fintype.card (Fin t ↪ Fin f.natDegree)
    let P := tPFast f t N c
    let cApprox := (labApproxP f a P).run O
    let valsSep := (tupleList t f.natDegree).map fun x =>
      (tupleSLP c x).evalApprox P fun i => cApprox.getD i (0, 0)
    (∀ x : Fin t ↪ Fin f.natDegree,
      ∃ B ∈ (orbitsWithValsFastP f a t c cApprox valsSep).run O, x ∈ B) ∧
    ∀ x y : Fin t ↪ Fin f.natDegree,
      ((∃ B ∈ (orbitsWithValsFastP f a t c cApprox valsSep).run O, x ∈ B ∧ y ∈ B) ↔
        ∃ π ∈ GalLab f ℓ, x.trans π.toEmbedding = y) := by
  have ⟨hm, _, _, _⟩ := hg
  set N := Fintype.card (Fin t ↪ Fin f.natDegree)
  set K := tKFast f t N c
  set P := tPFast f t N c
  set Psym := tSymPrec f t N c
  set Ωl := tupleList t f.natDegree
  set E := Ωl.map (tupleSLP c)
  set cApprox := (labApproxP f a P).run O
  set cSym := (if Psym ≤ P then pure cApprox else labApproxP f a Psym).run O
  have hcSym_eq : cSym = (labApproxP f a (max P Psym)).run O := by
    dsimp only [cSym]
    split_ifs with hle
    · rw [max_eq_left hle]; rfl
    · have hlt : P ≤ Psym := by omega
      rw [max_eq_right hlt]
  have hElen : E.length = N := by simp only [E, Ωl, List.length_map, length_tupleList, N]
  have hV : ∀ Q ∈ E, ‖slpVal ℓ Q‖ ≤ 2 ^ tV f t c := by
    intro Q hQ
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hQ
    rw [slpVal_tupleSLP]
    exact norm_tupleVal_le hm ℓ c hc x
  have herr : ∀ Q ∈ E,
      ‖toC (Q.evalApprox Psym fun i => cSym.getD i (0, 0)) - slpVal ℓ Q‖ ≤
        ((2 : ℝ) ^ (Nat.size E.length + (tV f t c + 2) * E.length + 2))⁻¹ := by
    intro Q hQ
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hQ
    rw [hcSym_eq, hElen, slpVal_tupleSLP]
    exact tupleVal_err_fast hO hg c x Psym (max P Psym)
      (Nat.size N + (tV f t c + 2) * N + 2) (le_max_right _ _)
      (by simp only [Psym, tSymPrec]; omega)
  set R := (symPolySLPFastOfApproxP cSym Psym E).run O
  have hR := symPolySLPFastOfApproxP_spec hO hg cSym Psym (tV f t c) E
    (tuple_stable_slp ℓ t c) hV herr
  rw [prod_tupleList_slp] at hR
  set v : (Fin t ↪ Fin f.natDegree) → ℂ := fun x => exprVal ℓ (tupleExpr c x)
  change R.map (Int.castRingHom ℂ) = ∏ x, (X - C (v x)) at hR
  have hRm : R.Monic := by
    refine monic_of_injective (Int.castRingHom ℂ).injective_int ?_
    rw [hR]
    exact monic_prod_of_monic _ _ fun x _ => monic_X_sub_C _
  obtain ⟨hF1, hF2⟩ := hO.lll R hRm
  set F := ansFactorQ O R
  set g : (Fin t ↪ Fin f.natDegree) → ℚ × ℚ := fun x =>
    (tupleSLP c x).evalApprox P fun i => cApprox.getD i (0, 0)
  set valsSep := Ωl.map g
  set blk : ℤ[X] → List (Fin t ↪ Fin f.natDegree) := fun h =>
    (blockFastP K (K + 2) Ωl valsSep h).run O
  have hrun : (orbitsWithValsFastP f a t c cApprox valsSep).run O = F.map blk := by
    dsimp only [orbitsWithValsFastP]
    rw [length_tupleList]
    by_cases hle : Psym ≤ P
    · have hc : cSym = cApprox := by simp only [cSym, hle, ↓reduceIte, Prog.run_pure']
      have hle' : tSymPrec f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c ≤
          tPFast f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c := hle
      simp only [hle', ↓reduceIte, Prog.run_bind, Prog.run_pure']
      rw [← hc, run_factorQP, Prog.run_mapM]
    · have hc : cSym = (labApproxP f a Psym).run O := by simp only [cSym, hle, ↓reduceIte]
      have hle' : ¬ tSymPrec f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c ≤
          tPFast f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c := hle
      simp only [hle', ↓reduceIte, Prog.run_bind]
      rw [← hc, run_factorQP, Prog.run_mapM]
  have haevalR : ∀ z : ℂ, aeval z R = ∏ x, (z - v x) := by
    intro z
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq, hR, eval_prod]
    simp
  have hroots : ∀ h ∈ F, ∀ z : ℂ, aeval z h = 0 → ∃ x, z = v x := by
    intro h hh z hz
    obtain ⟨q, hq⟩ : h ∣ R := hF2 ▸ List.dvd_prod hh
    have h0 : aeval z R = 0 := by rw [hq, map_mul, hz, zero_mul]
    rw [haevalR] at h0
    obtain ⟨x, -, hx⟩ := Finset.prod_eq_zero_iff.1 h0
    exact ⟨x, sub_eq_zero.1 hx⟩
  have hcover : ∀ x, ∃ h ∈ F, aeval (v x) h = 0 := by
    intro x
    have h0 : aeval (v x) R = 0 := by
      rw [haevalR]; exact Finset.prod_eq_zero (Finset.mem_univ x) (sub_self _)
    rw [← hF2, map_list_prod, List.prod_eq_zero_iff, List.mem_map] at h0
    obtain ⟨h, hh, h0⟩ := h0
    exact ⟨h, hh, h0⟩
  have hmemB : ∀ h ∈ F, ∀ y, y ∈ blk h ↔ aeval (v y) h = 0 := by
    intro h hh y
    have hmbf := mem_blockFast_iff hO hg hc hinj (hF1 h hh).1 (hF1 h hh).2 (hroots h hh) y
    dsimp only at hmbf
    simp only [blk, valsSep]
    rw [mem_run_blockFastP hO]
    exact ⟨fun ⟨_, hr⟩ => hmbf.1 hr, fun hy => ⟨mem_tupleList y, hmbf.2 hy⟩⟩
  dsimp only
  rw [hrun]
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · obtain ⟨h, hh, hx⟩ := hcover x
    exact ⟨blk h, List.mem_map.2 ⟨h, hh, rfl⟩, (hmemB h hh x).2 hx⟩
  · constructor
    · rintro ⟨B, hB, hxB, hyB⟩
      obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hB
      obtain ⟨π, hπ, he⟩ := orbit_of_factor ℓ tupleAct (tupleExpr c) (tupleExpr_equivariant ℓ t c)
        hinj (hF1 h hh).1 (hF1 h hh).2 ((hmemB h hh x).1 hxB) ((hmemB h hh y).1 hyB)
      exact ⟨π, hπ, he⟩
    · rintro ⟨π, hπ, he⟩
      obtain ⟨h, hh, hx⟩ := hcover x
      exact ⟨blk h, List.mem_map.2 ⟨h, hh, rfl⟩, (hmemB h hh x).2 hx, (hmemB h hh y).2
        (factor_of_orbit ℓ tupleAct (tupleExpr c) (tupleExpr_equivariant ℓ t c) hinj
          ⟨π, hπ, he⟩ hx)⟩

/-- Tuple orbit builder using early-exit candidate search, `gtTwoNegPow`, and tight linear-form
bounds.

Uncharged local steps: `tupleList t n` (`O(N t)` list cells), `firstSomeM` candidate scan,
evaluating `tupleSLP c` (`O(N t)` gates), and `gtTwoNegPow` checks. -/
def tupleOrbFastP (f : ℤ[X]) (a : List (ℚ × ℚ)) (t : ℕ) :
    GProg (List (List (Fin t ↪ Fin f.natDegree))) := do
  let Ωl := tupleList t f.natDegree
  let N := Ωl.length
  stepsLinP (N * (t + 1) + 1)
  let cands := (List.range (t * N ^ 2 + 1)).map (· + 1)
  let found ← firstSomeM (fun c => do
    let mv ← injCheckFastP f a t c
    pure (mv.map fun cv => (c, cv.1, cv.2))) cands
  match found with
  | none => pure []
  | some (c, cApprox, vals) => orbitsWithValsFastP f a t c cApprox vals

theorem tupleOrbFastP_spec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) (t : ℕ) :
    (∀ x : Fin t ↪ Fin f.natDegree, ∃ B ∈ (tupleOrbFastP f a t).run O, x ∈ B) ∧
      ∀ x y : Fin t ↪ Fin f.natDegree, ((∃ B ∈ (tupleOrbFastP f a t).run O, x ∈ B ∧ y ∈ B) ↔
        ∃ π ∈ GalLab f ℓ, x.trans π.toEmbedding = y) := by
  set Ωl := tupleList t f.natDegree
  set N := Ωl.length
  set cands := (List.range (t * N ^ 2 + 1)).map (· + 1)
  let body : ℕ → GProg (Option (ℕ × List (ℚ × ℚ) × List (ℚ × ℚ))) := fun c => do
    let mv ← injCheckFastP f a t c
    pure (mv.map fun cv => (c, cv.1, cv.2))
  obtain ⟨c₀, hc₀1, hc₀2, hc₀⟩ := exists_tuple_injective ℓ t
  have hmem_c0 : c₀ ∈ cands := by
    simp only [cands, List.mem_map, List.mem_range, N, Ωl, length_tupleList]
    exact ⟨c₀ - 1, by omega, by omega⟩
  have hsome_c0 : (body c₀).run O ≠ none := by
    simp only [body, Prog.run_bind, Prog.run_pure']
    have h1 := (injCheckFastP_spec hO hg t c₀ hc₀1).2 hc₀
    cases h : (injCheckFastP f a t c₀).run O <;> simp_all
  cases hnone : (body c₀).run O with
  | none => exact absurd hnone hsome_c0
  | some out₀ =>
    obtain ⟨out, hout⟩ := firstSomeM_isSome (g := body) hmem_c0 hnone
    obtain ⟨c, hc_mem, hc_run⟩ := firstSomeM_eq_some hout
    have hc1 : 1 ≤ c := by
      simp only [cands, List.mem_map, List.mem_range] at hc_mem
      obtain ⟨k, _, rfl⟩ := hc_mem
      omega
    simp only [body, Prog.run_bind, Prog.run_pure'] at hc_run
    rcases Option.map_eq_some_iff.1 hc_run with ⟨cv, hcv, rfl⟩
    have hcv_some : ((injCheckFastP f a t c).run O).isSome = true := by simp [hcv]
    have hinj := (injCheckFastP_spec hO hg t c hc1).1 hcv_some
    have hcApprox_eq : cv.1 =
        (labApproxP f a (tPFast f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c)).run O := by
      simp only [injCheckFastP, Prog.run_bind, Prog.run_pure', length_tupleList] at hcv
      split_ifs at hcv
      obtain ⟨rfl⟩ := Option.some.inj hcv
      rfl
    have hvals_eq : cv.2 = Ωl.map fun x => (tupleSLP c x).evalApprox
        (tPFast f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c)
        fun i => ((labApproxP f a (tPFast f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c)).run O).getD i (0, 0) := by
      simp only [injCheckFastP, Prog.run_bind, Prog.run_pure', length_tupleList] at hcv
      split_ifs at hcv
      obtain ⟨rfl⟩ := Option.some.inj hcv
      simp [Ωl]
    have hrun : (tupleOrbFastP f a t).run O =
        (orbitsWithValsFastP f a t c cv.1 cv.2).run O := by
      simp only [tupleOrbFastP, Prog.run_bind]
      change (match (firstSomeM body cands).run O with
        | none => pure []
        | some (c, cApprox, vals) => orbitsWithValsFastP f a t c cApprox vals).run O = _
      rw [hout]
    rw [hrun, hcApprox_eq, hvals_eq]
    exact orbitsWithValsFastP_spec hO hg hc1 hinj

theorem injCheckFastP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a t c, (injCheckFastP f a t c).cost O ≤
      K * (Fintype.card (Fin t ↪ Fin f.natDegree) + inSize f a + c + t + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := labApprox_cost hO hA
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨KA, hKA⟩ := hA
  let SZ : ℕ → ℕ := fun Y => 4 * Y + 2 + Y * (Y * (Y + 1) + 2)
  let KB : ℕ → ℕ := fun Y => (Y * (Y + 1) + Y + Y + 1) * (Y * Y) + 1
  let EB : ℕ → ℕ := fun Y => (4 * Y + 1) * (2 + (Y * (Y + 1) + 2) * (Y + 2)) + 1
  let PB : ℕ → ℕ := fun Y => KB Y + 2 + EB Y
  let E' : ℕ → ℕ := fun Y => (Y + PB Y) + matchExp (Y + PB Y) (Y + PB Y + 2) + 2
  let W : ℕ → ℕ := fun Y => KA * (Y + E' Y + 2) ^ KA + 12
  let AV : ℕ → ℕ := fun Y => 2 * ((SZ Y + W Y + 2) * (Y + 2) + 2 * PB Y + 4) + 6
  let G : ℕ → ℕ := fun Y =>
    K₁ * (Y + PB Y + 2) ^ K₁ +
    (Y * SZ Y + 1) * (K₀ * 3 ^ K₀) +
    Y * Y * (5 * (K₀ * (16 * AV Y + 6) ^ K₀))
  have hSZ : PolyB SZ := polyB_add (polyB_add (polyB_mul (polyB_const 4) polyB_id) (polyB_const 2))
    (polyB_mul polyB_id (polyB_add (polyB_mul polyB_id (polyB_add polyB_id (polyB_const 1)))
      (polyB_const 2)))
  have hKB : PolyB KB := polyB_add (polyB_mul (polyB_add (polyB_add (polyB_add
    (polyB_mul polyB_id (polyB_add polyB_id (polyB_const 1))) polyB_id) polyB_id) (polyB_const 1))
    (polyB_mul polyB_id polyB_id)) (polyB_const 1)
  have hEB : PolyB EB := polyB_add (polyB_mul (polyB_add (polyB_mul (polyB_const 4) polyB_id)
    (polyB_const 1)) (polyB_add (polyB_const 2) (polyB_mul (polyB_add (polyB_mul polyB_id
      (polyB_add polyB_id (polyB_const 1))) (polyB_const 2)) (polyB_add polyB_id (polyB_const 2)))))
    (polyB_const 1)
  have hPB : PolyB PB := polyB_add (polyB_add hKB (polyB_const 2)) hEB
  have hXP : PolyB fun Y => Y + PB Y := polyB_add polyB_id hPB
  have hE' : PolyB E' := polyB_add (polyB_add hXP (polyB_comp (h := fun Y => matchExp Y (Y + 2))
    (g := fun Y => Y + PB Y) polyB_matchExp hXP)) (polyB_const 2)
  have hW : PolyB W := polyB_add (polyB_mul (polyB_const KA)
    (polyB_pow (polyB_add (polyB_add polyB_id hE') (polyB_const 2)) KA)) (polyB_const 12)
  have hAV : PolyB AV := polyB_add (polyB_mul (polyB_const 2) (polyB_add (polyB_add
    (polyB_mul (polyB_add (polyB_add hSZ hW) (polyB_const 2)) (polyB_add polyB_id (polyB_const 2)))
    (polyB_mul (polyB_const 2) hPB)) (polyB_const 4))) (polyB_const 6)
  have hG : PolyB G := polyB_add (polyB_add
    (polyB_mul (polyB_const K₁) (polyB_pow (polyB_add hXP (polyB_const 2)) K₁))
    (polyB_mul (polyB_add (polyB_mul polyB_id hSZ) (polyB_const 1)) (polyB_const (K₀ * 3 ^ K₀))))
    (polyB_mul (polyB_mul polyB_id polyB_id) (polyB_mul (polyB_const 5)
      (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add (polyB_mul (polyB_const 16) hAV)
        (polyB_const 6)) K₀))))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a t c => le_trans ?_ (hK _)⟩
  set Y := Fintype.card (Fin t ↪ Fin f.natDegree) + inSize f a + c + t
  set N := Fintype.card (Fin t ↪ Fin f.natDegree)
  have hN : N ≤ Y := by omega
  have hps : polySize f ≤ Y := by simp only [Y, inSize]; omega
  have hKc : tKFast f t N c ≤ KB Y := tKFast_le_of f t N c Y hN hps (by omega) (by omega)
  have hEc : tErrExp f t c ≤ EB Y := tErrExp_le_of f t c Y hps (by omega) (by omega)
  have hPc : tPFast f t N c ≤ PB Y := by simp only [tPFast, PB]; omega
  set P := tPFast f t N c
  set Ωl := tupleList t f.natDegree
  set E := Ωl.map (tupleSLP c)
  have hsz : (E.map SLP.size).sum ≤ Y * SZ Y := by
    rw [List.map_map]
    have h := List.sum_le_length_nsmul (Ωl.map (SLP.size ∘ tupleSLP c)) (SZ Y) fun d hd => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hd
      exact (size_tupleSLP_le c x).trans (tSZ_le_of t c Y (by omega) (by omega))
    rw [List.length_map, length_tupleList, smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ hN)
  set cApprox := (labApproxP f a P).run O
  set P' := matchPrec f a P
  have hP' : P' ≤ E' Y := by
    have h1 := matchPrec_le f a P
    have h2 := matchExp_mono (n := inSize f a + P) (n' := Y + PB Y)
      (T := inSize f a + P + 2) (T' := Y + PB Y + 2) (by omega) (by omega)
    simp only [E']; omega
  have hcw : ∀ w ∈ cApprox, approxSize w ≤ KA * (Y + E' Y + 2) ^ KA + 6 := by
    intro w hw
    rcases labApprox_mem hO hw with hw | rfl
    · have h1 : approxSize w ≤ approxListSize (ansRoots O f P') := approxSize_le_of_mem hw
      have h2 := hKA (.approxRoots f P')
      change approxListSize (ansRoots O f P') ≤ KA * (polySize f + P' + 2) ^ KA at h2
      have h3 : KA * (polySize f + P' + 2) ^ KA ≤ KA * (Y + E' Y + 2) ^ KA :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      omega
    · rw [approxSize_zero]; omega
  have hy : ∀ i : Fin f.natDegree, approxSize (cApprox.getD i (0, 0)) ≤ W Y := fun i =>
    (approxSize_getD_le hcw i.1).trans (by simp only [W]; omega)
  set vals := E.map fun Q => Q.evalApprox P fun i => cApprox.getD i (0, 0)
  have hD0 : 0 < 2 ^ P := by positivity
  have hvals : ∀ w ∈ vals, approxSize w ≤ AV Y - 6 := by
    intro w hw
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hw
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hQ
    have hs := cSmall_evalApprox (tupleSLP c x) P (fun i => cApprox.getD i (0, 0)) hy
      ((size_tupleSLP_le c x).trans (tSZ_le_of t c Y (by omega) (by omega)))
      ((deg_tupleSLP_le c x).trans (by omega : t + 2 ≤ Y + 2))
    have h1 := ratSize_le_of_small hD0 (Nat.pow_le_pow_right (by norm_num) hPc) hs.1
    have h2 := ratSize_le_of_small hD0 (Nat.pow_le_pow_right (by norm_num) hPc) hs.2
    show approxSize ((tupleSLP c x).evalApprox P fun i => cApprox.getD i (0, 0)) ≤ _
    unfold approxSize; simp only [AV, SZ]; omega
  have hvlen : vals.length = N := by simp only [vals, E, Ωl, List.length_map, length_tupleList, N]
  have hv_all : ∀ k, approxSize (vals.getD k (0, 0)) ≤ AV Y := fun k =>
    (approxSize_getD_le hvals k).trans (by simp only [AV]; omega)
  have hc1 : (labApproxP f a P).cost O ≤ K₁ * (Y + PB Y + 2) ^ K₁ :=
    (hK₁ f a P).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hc2 : (stepsLinP ((E.map SLP.size).sum + 1)).cost O ≤ (Y * SZ Y + 1) * (K₀ * 3 ^ K₀) :=
    (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ (by omega))
  have hc3 : (pairCheckFastP (tKFast f t N c) vals).cost O ≤
      Y * Y * (5 * (K₀ * (16 * AV Y + 6) ^ K₀)) := by
    refine (cost_pairCheckFastP hO hK₀ _ vals hv_all).trans ?_
    rw [hvlen]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hN hN)
  simp only [injCheckFastP, Prog.cost_bind, Prog.cost_pure', add_zero, length_tupleList]
  change (labApproxP f a P).cost O + ((stepsLinP ((E.map SLP.size).sum + 1)).cost O +
    ((pairCheckFastP (tKFast f t N c) vals).cost O + 0)) ≤ G Y
  simp only [G]
  omega

theorem orbitsWithValsFastP_size_and_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a t c,
      let N := Fintype.card (Fin t ↪ Fin f.natDegree)
      let P := tPFast f t N c
      let cApprox := (labApproxP f a P).run O
      let valsSep := (tupleList t f.natDegree).map fun x =>
        (tupleSLP c x).evalApprox P fun i => cApprox.getD i (0, 0)
      (((orbitsWithValsFastP f a t c cApprox valsSep).run O).map List.length).sum ≤
          K * (N + inSize f a + c + t + 2) ^ K ∧
        (orbitsWithValsFastP f a t c cApprox valsSep).cost O ≤
          K * (N + inSize f a + c + t + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := labApprox_cost hO hA
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨KA, hKA⟩ := hA
  let SZ : ℕ → ℕ := fun Y => 4 * Y + 2 + Y * (Y * (Y + 1) + 2)
  let MS : ℕ → ℕ := fun Y => Y * (SZ Y + Y + 2) + Y
  let KB : ℕ → ℕ := fun Y => (Y * (Y + 1) + Y + Y + 1) * (Y * Y) + 1
  let EB : ℕ → ℕ := fun Y => (4 * Y + 1) * (2 + (Y * (Y + 1) + 2) * (Y + 2)) + 1
  let PB : ℕ → ℕ := fun Y => KB Y + 2 + EB Y + (Y + (Y * (Y + 1) + Y + Y + 2) * Y + EB Y + 2)
  let E' : ℕ → ℕ := fun Y => (Y + PB Y) + matchExp (Y + PB Y) (Y + PB Y + 2) + 2
  let W : ℕ → ℕ := fun Y => KA * (Y + E' Y + 2) ^ KA + 12
  let mS : ℕ → ℕ := fun Y => (MS Y + W Y + 2) * MS Y
  let S1 : ℕ → ℕ := fun Y => prodSize (MS Y) 1 (mS Y) (PB Y)
  let S2 : ℕ → ℕ := fun Y => 1 + MS Y * (mS Y + 2) + 2 * (MS Y * PB Y) + 4
  let Rz : ℕ → ℕ := fun Y => (MS Y + 1) * (S2 Y + 1) + 2
  let HB : ℕ → ℕ := fun Y => KA * (Rz Y + 2) ^ KA
  let QB : ℕ → ℕ := fun Y => HB Y + KB Y + 2
  let AVt : ℕ → ℕ := fun Y => 2 * ((SZ Y + W Y + 2) * (Y + 2) + 2 * PB Y + 4) + 6
  let AB : ℕ → ℕ := fun Y => KA * (QB Y + 2) ^ KA + AVt Y + 6
  let BB : ℕ → ℕ := fun Y => K₀ * (QB Y + 2) ^ K₀ + Y * ((AB Y * 5) * (K₀ * (16 * AB Y + 6) ^ K₀))
  let G : ℕ → ℕ := fun Y =>
    HB Y * Y +
    K₁ * (Y + PB Y + 2) ^ K₁ +
    ((MS Y + 1) * (K₀ * 3 ^ K₀) + MS Y * (8 * (MS Y + 1)) * (K₀ * (S1 Y + 2) ^ K₀) +
      (MS Y + 1) * (K₀ * (S2 Y + 2) ^ K₀)) +
    K₀ * (Rz Y + 2) ^ K₀ +
    HB Y * BB Y
  have hSZ : PolyB SZ := polyB_add (polyB_add (polyB_mul (polyB_const 4) polyB_id) (polyB_const 2))
    (polyB_mul polyB_id (polyB_add (polyB_mul polyB_id (polyB_add polyB_id (polyB_const 1)))
      (polyB_const 2)))
  have hMS : PolyB MS := polyB_add (polyB_mul polyB_id (polyB_add (polyB_add hSZ polyB_id)
    (polyB_const 2))) polyB_id
  have hKB : PolyB KB := polyB_add (polyB_mul (polyB_add (polyB_add (polyB_add
    (polyB_mul polyB_id (polyB_add polyB_id (polyB_const 1))) polyB_id) polyB_id) (polyB_const 1))
    (polyB_mul polyB_id polyB_id)) (polyB_const 1)
  have hEB : PolyB EB := polyB_add (polyB_mul (polyB_add (polyB_mul (polyB_const 4) polyB_id)
    (polyB_const 1)) (polyB_add (polyB_const 2) (polyB_mul (polyB_add (polyB_mul polyB_id
      (polyB_add polyB_id (polyB_const 1))) (polyB_const 2)) (polyB_add polyB_id (polyB_const 2)))))
    (polyB_const 1)
  have hPB : PolyB PB := polyB_add (polyB_add (polyB_add hKB (polyB_const 2)) hEB)
    (polyB_add (polyB_add (polyB_add polyB_id (polyB_mul (polyB_add (polyB_add (polyB_add
      (polyB_mul polyB_id (polyB_add polyB_id (polyB_const 1))) polyB_id) polyB_id)
      (polyB_const 2)) polyB_id)) hEB) (polyB_const 2))
  have hXP : PolyB fun Y => Y + PB Y := polyB_add polyB_id hPB
  have hE' : PolyB E' := polyB_add (polyB_add hXP (polyB_comp (h := fun Y => matchExp Y (Y + 2))
    (g := fun Y => Y + PB Y) polyB_matchExp hXP)) (polyB_const 2)
  have hW : PolyB W := polyB_add (polyB_mul (polyB_const KA)
    (polyB_pow (polyB_add (polyB_add polyB_id hE') (polyB_const 2)) KA)) (polyB_const 12)
  have hmS : PolyB mS := polyB_mul (polyB_add (polyB_add hMS hW) (polyB_const 2)) hMS
  have hS1 : PolyB S1 := by
    have := polyB_mul (polyB_const 2) (polyB_add (polyB_add (polyB_add (polyB_add
      (polyB_add (polyB_const 1) (polyB_mul hMS (polyB_add hmS (polyB_const 2)))) hmS)
      (polyB_const 1)) (polyB_mul (polyB_const 2) (polyB_mul (polyB_mul (polyB_add hMS
        (polyB_const 1)) (polyB_const 1)) hPB))) (polyB_const 4))
    exact polyB_mono this fun Y => le_rfl
  have hS2 : PolyB S2 := polyB_add (polyB_add (polyB_add (polyB_const 1) (polyB_mul hMS
    (polyB_add hmS (polyB_const 2)))) (polyB_mul (polyB_const 2) (polyB_mul hMS hPB)))
    (polyB_const 4)
  have hRz : PolyB Rz := polyB_add (polyB_mul (polyB_add hMS (polyB_const 1))
    (polyB_add hS2 (polyB_const 1))) (polyB_const 2)
  have hHB : PolyB HB := polyB_mul (polyB_const KA) (polyB_pow (polyB_add hRz (polyB_const 2)) KA)
  have hQB : PolyB QB := polyB_add (polyB_add hHB hKB) (polyB_const 2)
  have hAVt : PolyB AVt := polyB_add (polyB_mul (polyB_const 2) (polyB_add (polyB_add
    (polyB_mul (polyB_add (polyB_add hSZ hW) (polyB_const 2)) (polyB_add polyB_id (polyB_const 2)))
    (polyB_mul (polyB_const 2) hPB)) (polyB_const 4))) (polyB_const 6)
  have hAB : PolyB AB := polyB_add (polyB_add (polyB_mul (polyB_const KA) (polyB_pow
    (polyB_add hQB (polyB_const 2)) KA)) hAVt) (polyB_const 6)
  have hBB : PolyB BB := polyB_add (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add hQB
    (polyB_const 2)) K₀)) (polyB_mul polyB_id (polyB_mul (polyB_mul hAB (polyB_const 5))
      (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add (polyB_mul (polyB_const 16) hAB)
        (polyB_const 6)) K₀))))
  have hG : PolyB G := by
    have p1 := polyB_mul hHB polyB_id
    have p2 := polyB_mul (polyB_const K₁) (polyB_pow (polyB_add hXP (polyB_const 2)) K₁)
    have p3 := polyB_add (polyB_add (polyB_mul (polyB_add hMS (polyB_const 1))
      (polyB_const (K₀ * 3 ^ K₀))) (polyB_mul (polyB_mul hMS (polyB_mul (polyB_const 8)
        (polyB_add hMS (polyB_const 1)))) (polyB_mul (polyB_const K₀)
          (polyB_pow (polyB_add hS1 (polyB_const 2)) K₀))))
      (polyB_mul (polyB_add hMS (polyB_const 1)) (polyB_mul (polyB_const K₀)
        (polyB_pow (polyB_add hS2 (polyB_const 2)) K₀)))
    have p4 := polyB_mul (polyB_const K₀) (polyB_pow (polyB_add hRz (polyB_const 2)) K₀)
    have p5 := polyB_mul hHB hBB
    exact polyB_add (polyB_add (polyB_add (polyB_add p1 p2) p3) p4) p5
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a t c => ?_⟩
  set N := Fintype.card (Fin t ↪ Fin f.natDegree)
  set Y := N + inSize f a + c + t
  have hKY := hK Y
  have hN : N ≤ Y := by omega
  have hps : polySize f ≤ Y := by simp only [Y, inSize]; omega
  have hKc : tKFast f t N c ≤ KB Y := tKFast_le_of f t N c Y hN hps (by omega) (by omega)
  have hEc : tErrExp f t c ≤ EB Y := tErrExp_le_of f t c Y hps (by omega) (by omega)
  have hPc : tPFast f t N c ≤ PB Y := by simp only [tPFast, PB]; omega
  have hPsym_le : tSymPrec f t N c ≤ PB Y := by
    have hszN : Nat.size N ≤ N := Nat.size_le.2 Nat.lt_two_pow_self
    have hbc : bitLen (c : ℤ) ≤ Y + 1 := (bitLen_nat_le c).trans (by omega)
    have hV : tV f t c ≤ Y * (Y + 1) + Y + Y := by
      simp only [tV]; have := Nat.mul_le_mul (by omega : t ≤ Y) hbc; omega
    have hmul : (tV f t c + 2) * N ≤ (Y * (Y + 1) + Y + Y + 2) * Y :=
      Nat.mul_le_mul (by omega) hN
    simp only [tSymPrec, PB]; omega
  set Kc := tKFast f t N c
  set P := tPFast f t N c
  set Psym := tSymPrec f t N c
  set Ωl := tupleList t f.natDegree
  set E := Ωl.map (tupleSLP c)
  have hElen : E.length ≤ MS Y := by
    simp only [E, Ωl, List.length_map, length_tupleList, MS]; omega
  have hEmeas : (E.map slpMeasure).sum ≤ MS Y := by
    rw [List.map_map]
    have h := List.sum_le_length_nsmul (Ωl.map (slpMeasure ∘ tupleSLP c)) (SZ Y + (Y + 2))
      fun d hd => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hd
        exact (slpMeasure_tupleSLP_le c x).trans (Nat.add_le_add
          (tSZ_le_of t c Y (by omega) (by omega)) (by omega))
    rw [List.length_map, length_tupleList, smul_eq_mul] at h
    change _ ≤ N * (SZ Y + (Y + 2)) at h
    have hmul : N * (SZ Y + (Y + 2)) ≤ Y * (SZ Y + Y + 2) := by
      rw [← Nat.add_assoc (SZ Y) Y 2]
      exact Nat.mul_le_mul hN le_rfl
    exact h.trans (hmul.trans (Nat.le_add_right _ _))
  have hw_bound : ∀ P_arg ≤ PB Y, ∀ i,
      approxSize (((labApproxP f a P_arg).run O).getD i (0, 0)) ≤ W Y := by
    intro P_arg hP_arg i
    set P' := matchPrec f a P_arg
    have hP' : P' ≤ E' Y := by
      have h1 := matchPrec_le f a P_arg
      have h2 := matchExp_mono (n := inSize f a + P_arg) (n' := Y + PB Y)
        (T := inSize f a + P_arg + 2) (T' := Y + PB Y + 2) (by omega) (by omega)
      simp only [E']; omega
    have hcw : ∀ w ∈ (labApproxP f a P_arg).run O,
        approxSize w ≤ KA * (Y + E' Y + 2) ^ KA + 6 := by
      intro w hw
      rcases labApprox_mem hO hw with hw | rfl
      · have h1 : approxSize w ≤ approxListSize (ansRoots O f P') := approxSize_le_of_mem hw
        have h2 := hKA (.approxRoots f P')
        change approxListSize (ansRoots O f P') ≤ KA * (polySize f + P' + 2) ^ KA at h2
        have h3 : KA * (polySize f + P' + 2) ^ KA ≤ KA * (Y + E' Y + 2) ^ KA :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        omega
      · rw [approxSize_zero]; omega
    exact (approxSize_getD_le hcw i).trans (by simp only [W]; omega)
  set cApprox := (labApproxP f a P).run O
  set valsSep := Ωl.map fun x => (tupleSLP c x).evalApprox P fun i => cApprox.getD i (0, 0)
  have hyP : ∀ i, approxSize (cApprox.getD i (0, 0)) ≤ W Y := hw_bound P hPc
  have hD0_P : 0 < 2 ^ P := by positivity
  have hvalsSep : ∀ v ∈ valsSep, approxSize v ≤ AB Y := by
    intro v hv
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv
    have hs := cSmall_evalApprox (tupleSLP c x) P (fun i => cApprox.getD i (0, 0))
      (fun i => hyP i.1) ((size_tupleSLP_le c x).trans (tSZ_le_of t c Y (by omega) (by omega)))
      ((deg_tupleSLP_le c x).trans (by omega : t + 2 ≤ Y + 2))
    have h1 := ratSize_le_of_small hD0_P (Nat.pow_le_pow_right (by norm_num) hPc) hs.1
    have h2 := ratSize_le_of_small hD0_P (Nat.pow_le_pow_right (by norm_num) hPc) hs.2
    show approxSize ((tupleSLP c x).evalApprox P fun i => cApprox.getD i (0, 0)) ≤ AB Y
    unfold approxSize; simp only [AB, AVt, SZ]; omega
  set cSym := (if Psym ≤ P then pure cApprox else labApproxP f a Psym).run O
  have hcSym_W : ∀ i, approxSize (cSym.getD i (0, 0)) ≤ W Y := by
    dsimp only [cSym]
    split_ifs
    · exact hyP
    · exact hw_bound Psym hPsym_le
  have hsym := symPolySLPFastOfApproxP_cost hO hK₀ cSym Psym E hElen hEmeas hcSym_W hPsym_le
  set R := (symPolySLPFastOfApproxP cSym Psym E).run O
  set F := ansFactorQ O R
  have hR_sz : polySize R ≤ Rz Y := hsym.1
  have hF : (F.map polySize).sum + 1 ≤ HB Y := by
    have h := hKA (.factorQ R)
    change (F.map polySize).sum + 1 ≤ KA * (polySize R + 2) ^ KA at h
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hFlen : F.length ≤ HB Y := by
    have := List.length_le_sum_of_one_le (F.map polySize) fun i hi => by
      obtain ⟨h, -, rfl⟩ := List.mem_map.1 hi; exact one_le_polySize h
    rw [List.length_map] at this
    omega
  constructor
  · have hrun : (orbitsWithValsFastP f a t c cApprox valsSep).run O =
        F.map fun h => (blockFastP Kc (Kc + 2) Ωl valsSep h).run O := by
      dsimp only [orbitsWithValsFastP]
      rw [length_tupleList]
      by_cases hle : Psym ≤ P
      · have hc : cSym = cApprox := by simp only [cSym, hle, ↓reduceIte, Prog.run_pure']
        have hle' : tSymPrec f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c ≤
            tPFast f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c := hle
        simp only [hle', ↓reduceIte, Prog.run_bind, Prog.run_pure']
        rw [← hc, run_factorQP, Prog.run_mapM]
      · have hc : cSym = (labApproxP f a Psym).run O := by simp only [cSym, hle, ↓reduceIte]
        have hle' : ¬ tSymPrec f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c ≤
            tPFast f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c := hle
        simp only [hle', ↓reduceIte, Prog.run_bind]
        rw [← hc, run_factorQP, Prog.run_mapM]
    rw [hrun]
    have hsum := List.sum_le_length_nsmul
      (F.map (List.length ∘ fun h => (blockFastP Kc (Kc + 2) Ωl valsSep h).run O)) Y fun d hd => by
        obtain ⟨h, -, rfl⟩ := List.mem_map.1 hd
        exact (length_run_blockFastP_le Kc (Kc + 2) Ωl valsSep h).trans
          (by simp only [Ωl, length_tupleList]; omega)
    rw [List.map_map]
    rw [List.length_map, smul_eq_mul] at hsum
    have hmul : F.length * Y ≤ HB Y * Y := Nat.mul_le_mul_right _ hFlen
    refine (hsum.trans hmul).trans ?_
    refine le_trans ?_ hKY
    simp only [G]; omega
  · have hc_lab : (if Psym ≤ P then pure cApprox else labApproxP f a Psym).cost O ≤
        K₁ * (Y + PB Y + 2) ^ K₁ := by
      split_ifs
      · simp
      · exact (hK₁ f a Psym).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hc_sym : (symPolySLPFastOfApproxP cSym Psym E).cost O ≤
        (MS Y + 1) * (K₀ * 3 ^ K₀) + MS Y * (8 * (MS Y + 1)) * (K₀ * (S1 Y + 2) ^ K₀) +
          (MS Y + 1) * (K₀ * (S2 Y + 2) ^ K₀) := hsym.2
    have hc_fac : (factorQP R).cost O ≤ K₀ * (Rz Y + 2) ^ K₀ := by
      change O.cost (.factorQ R) + 0 ≤ _
      rw [add_zero]
      exact (hK₀ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
        change polySize R + 2 ≤ Rz Y + 2; omega) _))
    have hblock : ∀ h ∈ F, (blockFastP Kc (Kc + 2) Ωl valsSep h).cost O ≤ BB Y := by
      intro h hh
      have hh' : polySize h ≤ HB Y := by
        have := List.le_sum_of_mem (List.mem_map_of_mem (f := polySize) hh); omega
      have hq : (Query.approxRoots h (Kc + 2)).size ≤ QB Y := by simp only [Query.size, QB]; omega
      set rs := ansRoots O h (Kc + 2)
      have hrs : approxListSize rs ≤ KA * (QB Y + 2) ^ KA :=
        (hKA (.approxRoots h (Kc + 2))).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      have hrA : ∀ r ∈ rs, approxSize r ≤ AB Y := fun r hr => by
        have := approxSize_le_of_mem hr; simp only [AB]; omega
      have hrlen : rs.length ≤ AB Y := by
        have := length_le_approxListSize rs; simp only [AB]; omega
      have hc_ap : (approxP h (Kc + 2)).cost O ≤ K₀ * (QB Y + 2) ^ K₀ := by
        change O.cost (.approxRoots h (Kc + 2)) + 0 ≤ _
        rw [add_zero]
        exact (hK₀ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      have hc_cl : ((Ωl.zip valsSep).mapM fun (p : (Fin t ↪ Fin f.natDegree) × (ℚ × ℚ)) => do
          let b ← closeFastP Kc p.2 rs
          pure (p.1, b)).cost O ≤ Y * ((AB Y * 5) * (K₀ * (16 * AB Y + 6) ^ K₀)) := by
        refine (Prog.cost_mapM_le O _ _ (c := (AB Y * 5) * (K₀ * (16 * AB Y + 6) ^ K₀))
          fun p hp => ?_).trans ?_
        · simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
          have hp2 : p.2 ∈ valsSep := (List.of_mem_zip hp).2
          refine (cost_closeFastP hO hK₀ Kc p.2 rs hrA (hvalsSep _ hp2)).trans ?_
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hrlen)
        · refine Nat.mul_le_mul_right _ ?_
          rw [List.length_zip]
          exact (min_le_left _ _).trans (by simp only [Ωl, length_tupleList]; exact hN)
      simp only [blockFastP, Prog.cost_bind, Prog.cost_pure', add_zero]
      change (approxP h (Kc + 2)).cost O + ((Ωl.zip valsSep).mapM
          fun (p : (Fin t ↪ Fin f.natDegree) × (ℚ × ℚ)) => do
          let b ← closeFastP Kc p.2 rs
          pure (p.1, b)).cost O ≤ BB Y
      simp only [BB]; omega
    have hc_map : (F.mapM (blockFastP Kc (Kc + 2) Ωl valsSep)).cost O ≤ HB Y * BB Y :=
      (Prog.cost_mapM_le O _ _ (c := BB Y) hblock).trans (Nat.mul_le_mul_right _ hFlen)
    dsimp only [orbitsWithValsFastP]
    rw [length_tupleList]
    by_cases hle : Psym ≤ P
    · have hc : cSym = cApprox := by simp only [cSym, hle, ↓reduceIte, Prog.run_pure']
      have hsym_eq : symPolySLPFastOfApproxP cApprox
          (tSymPrec f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c)
          ((tupleList t f.natDegree).map (tupleSLP c)) =
          symPolySLPFastOfApproxP cSym Psym E := by
        rw [← hc]
      have hle' : tSymPrec f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c ≤
          tPFast f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c := hle
      simp only [hle', ↓reduceIte, Prog.cost_bind, Prog.cost_pure', zero_add, Prog.run_pure']
      have hsym_c : (symPolySLPFastOfApproxP cApprox
          (tSymPrec f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c)
          ((tupleList t f.natDegree).map (tupleSLP c))).cost O =
          (symPolySLPFastOfApproxP cSym Psym E).cost O := by rw [hsym_eq]
      have hsym_r : (symPolySLPFastOfApproxP cApprox
          (tSymPrec f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c)
          ((tupleList t f.natDegree).map (tupleSLP c))).run O = R := by rw [hsym_eq]
      rw [hsym_c, hsym_r, run_factorQP]
      have hmap_c : (F.mapM (blockFastP
          (tKFast f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c)
          (tKFast f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c + 2)
          (tupleList t f.natDegree) valsSep)).cost O =
          (F.mapM (blockFastP Kc (Kc + 2) Ωl valsSep)).cost O := rfl
      rw [hmap_c]
      refine le_trans ?_ hKY
      simp only [G]; omega
    · have hc : cSym = (labApproxP f a Psym).run O := by simp only [cSym, hle, ↓reduceIte]
      have hc_l : (labApproxP f a Psym).cost O ≤ K₁ * (Y + PB Y + 2) ^ K₁ := by
        simpa only [hle, ↓reduceIte] using hc_lab
      have hsym_eq : symPolySLPFastOfApproxP ((labApproxP f a
          (tSymPrec f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c)).run O)
          (tSymPrec f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c)
          ((tupleList t f.natDegree).map (tupleSLP c)) =
          symPolySLPFastOfApproxP cSym Psym E := by
        have hc' : (labApproxP f a (tSymPrec f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c)).run O =
            cSym := by rw [hc]
        rw [hc']
      have hle' : ¬ tSymPrec f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c ≤
          tPFast f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c := hle
      simp only [hle', ↓reduceIte, Prog.cost_bind]
      have hlab_c : (labApproxP f a (tSymPrec f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c)).cost O =
          (labApproxP f a Psym).cost O := rfl
      have hsym_c : (symPolySLPFastOfApproxP ((labApproxP f a
          (tSymPrec f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c)).run O)
          (tSymPrec f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c)
          ((tupleList t f.natDegree).map (tupleSLP c))).cost O =
          (symPolySLPFastOfApproxP cSym Psym E).cost O := by rw [hsym_eq]
      have hsym_r : (symPolySLPFastOfApproxP ((labApproxP f a
          (tSymPrec f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c)).run O)
          (tSymPrec f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c)
          ((tupleList t f.natDegree).map (tupleSLP c))).run O = R := by rw [hsym_eq]
      rw [hlab_c, hsym_c, hsym_r, run_factorQP]
      have hmap_c : (F.mapM (blockFastP
          (tKFast f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c)
          (tKFast f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c + 2)
          (tupleList t f.natDegree) valsSep)).cost O =
          (F.mapM (blockFastP Kc (Kc + 2) Ωl valsSep)).cost O := rfl
      rw [hmap_c]
      refine le_trans ?_ hKY
      simp only [G]; omega

theorem tupleOrbFastP_size_and_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) (t : ℕ) :
    ∃ K : ℕ, ∀ f a,
      (((tupleOrbFastP f a t).run O).map List.length).sum ≤ K * (f.natDegree ^ t + inSize f a + 2) ^ K ∧
      (tupleOrbFastP f a t).cost O ≤ K * (f.natDegree ^ t + inSize f a + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := injCheckFastP_cost hO hA
  obtain ⟨K₂, hK₂⟩ := orbitsWithValsFastP_size_and_cost hO hA
  obtain ⟨K₀, hK₀⟩ := hO.cost
  let Cm : ℕ → ℕ := fun X => t * X ^ 2 + 1
  let G : ℕ → ℕ := fun X =>
    K₂ * (X + X + Cm X + t + 2) ^ K₂ +
    (X * (t + 1) + 1) * (K₀ * 3 ^ K₀) +
    Cm X * (K₁ * (X + X + Cm X + t + 2) ^ K₁)
  have hCm : PolyB Cm := polyB_add (polyB_mul (polyB_const t) (polyB_pow polyB_id 2)) (polyB_const 1)
  have hA2 : PolyB fun X => X + X + Cm X + t + 2 :=
    polyB_add (polyB_add (polyB_add (polyB_add polyB_id polyB_id) hCm) (polyB_const t))
      (polyB_const 2)
  have hG : PolyB G := polyB_add (polyB_add
    (polyB_mul (polyB_const K₂) (polyB_pow hA2 K₂))
    (polyB_mul (polyB_add (polyB_mul polyB_id (polyB_const (t + 1))) (polyB_const 1))
      (polyB_const (K₀ * 3 ^ K₀))))
    (polyB_mul hCm (polyB_mul (polyB_const K₁) (polyB_pow hA2 K₁)))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a => ?_⟩
  set X := f.natDegree ^ t + inSize f a
  have hKX := hK X
  set N := Fintype.card (Fin t ↪ Fin f.natDegree)
  have hN : N ≤ X := (card_tuples_le t f.natDegree).trans (by omega)
  have hCmX : t * N ^ 2 + 1 ≤ Cm X := by
    simp only [Cm]; have := Nat.pow_le_pow_left hN 2; have := Nat.mul_le_mul_left t this; omega
  have hinX : inSize f a ≤ X := by omega
  set cands := (List.range (t * N ^ 2 + 1)).map (· + 1)
  let body : ℕ → GProg (Option (ℕ × List (ℚ × ℚ) × List (ℚ × ℚ))) := fun c => do
    let mv ← injCheckFastP f a t c
    pure (mv.map fun cv => (c, cv.1, cv.2))
  have hc_mem : ∀ c ∈ cands, c ≤ Cm X := by
    intro c hc
    simp only [cands, List.mem_map, List.mem_range] at hc
    obtain ⟨k, hk, rfl⟩ := hc
    omega
  have hfound_prop : ∀ o : Option (ℕ × List (ℚ × ℚ) × List (ℚ × ℚ)),
      (firstSomeM body cands).run O = o →
      match o with
      | none => True
      | some (c, cApprox, vals) =>
        c ≤ Cm X ∧
        cApprox = (labApproxP f a (tPFast f t N c)).run O ∧
        vals = (tupleList t f.natDegree).map fun x =>
          (tupleSLP c x).evalApprox (tPFast f t N c) fun i => cApprox.getD i (0, 0) := by
    intro o ho
    cases o with
    | none => trivial
    | some p =>
      rcases p with ⟨c, cApprox, vals⟩
      obtain ⟨c', hc'_mem, hc'_run⟩ := firstSomeM_eq_some ho
      simp only [body, Prog.run_bind, Prog.run_pure'] at hc'_run
      rcases Option.map_eq_some_iff.1 hc'_run with ⟨cv, hcv, heq⟩
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
      have hcv' := hcv
      simp only [injCheckFastP, Prog.run_bind, Prog.run_pure', length_tupleList] at hcv'
      split_ifs at hcv'
      obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj hcv')
      refine ⟨hc_mem c' hc'_mem, h1.symm, ?_⟩
      rw [← h2, ← h1, List.map_map]
      rfl
  have hfp := hfound_prop ((firstSomeM body cands).run O) rfl
  constructor
  · simp only [tupleOrbFastP, Prog.run_bind, length_tupleList]
    cases hres : (firstSomeM body cands).run O with
    | none => simp
    | some p =>
      rcases p with ⟨c, cApprox, vals⟩
      rw [hres] at hfp
      obtain ⟨hc_le, hcA, hv⟩ := hfp
      dsimp only
      dsimp only [N] at hcA hv
      rw [hv, hcA]
      have hsz := (hK₂ f a t c).1
      have hbase : N + inSize f a + c + t + 2 ≤ X + X + Cm X + t + 2 := by omega
      have hpow : K₂ * (N + inSize f a + c + t + 2) ^ K₂ ≤
          K₂ * (X + X + Cm X + t + 2) ^ K₂ :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
      refine hsz.trans (hpow.trans (le_trans ?_ hKX))
      simp only [G]; omega
  · have hs1 : (stepsLinP (N * (t + 1) + 1)).cost O ≤ (X * (t + 1) + 1) * (K₀ * 3 ^ K₀) :=
      (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ (by
        have := Nat.mul_le_mul_right (t + 1) hN; omega))
    have hcands_cost : (firstSomeM body cands).cost O ≤
        Cm X * (K₁ * (X + X + Cm X + t + 2) ^ K₁) := by
      refine (cost_firstSomeM_le O body cands (c := K₁ * (X + X + Cm X + t + 2) ^ K₁)
        fun c hc => ?_).trans ?_
      · simp only [body, Prog.cost_bind, Prog.cost_pure', add_zero]
        have hc_le := hc_mem c hc
        have hbase1 : N + inSize f a + c + t + 2 ≤ X + X + Cm X + t + 2 := by omega
        exact (hK₁ f a t c).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase1 _))
      · have hlen : cands.length ≤ Cm X := by simp [cands, hCmX]
        exact Nat.mul_le_mul_right _ hlen
    have htail : (match (firstSomeM body cands).run O with
        | none => (pure [] : GProg (List (List (Fin t ↪ Fin f.natDegree))))
        | some (c, cApprox, vals) => orbitsWithValsFastP f a t c cApprox vals).cost O ≤
        K₂ * (X + X + Cm X + t + 2) ^ K₂ := by
      cases hres : (firstSomeM body cands).run O with
      | none => simp
      | some p =>
        rcases p with ⟨c, cApprox, vals⟩
        rw [hres] at hfp
        obtain ⟨hc_le, hcA, hv⟩ := hfp
        dsimp only
        dsimp only [N] at hcA hv
        rw [hv, hcA]
        have hcost := (hK₂ f a t c).2
        have hbase2 : N + inSize f a + c + t + 2 ≤ X + X + Cm X + t + 2 := by omega
        exact hcost.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase2 _))
    dsimp only [tupleOrbFastP]
    rw [Prog.cost_bind]
    rw [Prog.cost_bind]
    rw [length_tupleList]
    refine (Nat.add_le_add hs1 (Nat.add_le_add hcands_cost htail)).trans (le_trans ?_ hKX)
    simp only [G]; omega

theorem tupleOrbFastP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) (t : ℕ) :
    ∃ K : ℕ, ∀ f a, (tupleOrbFastP f a t).cost O ≤ K * (f.natDegree ^ t + inSize f a + 2) ^ K :=
  let ⟨K, hK⟩ := tupleOrbFastP_size_and_cost hO hA t
  ⟨K, fun f a => (hK f a).2⟩

theorem tupleOrbFastP_size {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) (t : ℕ) :
    ∃ K : ℕ, ∀ f a, (((tupleOrbFastP f a t).run O).map List.length).sum ≤
      K * (f.natDegree ^ t + inSize f a + 2) ^ K :=
  let ⟨K, hK⟩ := tupleOrbFastP_size_and_cost hO hA t
  ⟨K, fun f a => (hK f a).1⟩

end FastResolvents

/-!
## 4. Symmetrized Orbital Graphs, FHS Wrapper, and Lemma B Block-System Resolvents
-/



section OrbitalLemmaB

/-! ### Part 4A: Symmetrized 2-orbital graphs, FHS wrapper, and bounded tuple-orbit wrappers -/

/-- Explicit symmetrization of a `GraphData` Boolean adjacency matrix with `false` diagonal. -/
def symGraphData (Γ : GraphData) : GraphData :=
  ⟨Γ.N, fun i j => !decide (i = j) && (Γ.adj i j || Γ.adj j i)⟩

@[simp] theorem symGraphData_N (Γ : GraphData) : (symGraphData Γ).N = Γ.N := rfl

theorem symGraphData_adj_symm (Γ : GraphData) (i j : Fin (symGraphData Γ).N) :
    (symGraphData Γ).adj i j = (symGraphData Γ).adj j i := by
  by_cases h : i = j
  · subst h; rfl
  · have hne : j ≠ i := Ne.symm h
    change (!decide (i = j) && (Γ.adj i j || Γ.adj j i)) =
      (!decide (j = i) && (Γ.adj j i || Γ.adj i j))
    rw [decide_eq_false h, decide_eq_false hne, Bool.or_comm]

theorem symGraphData_adj_irrefl (Γ : GraphData) (i : Fin (symGraphData Γ).N) :
    (symGraphData Γ).adj i i = false := by
  change (!decide (i = i) && (Γ.adj i i || Γ.adj i i)) = false
  rw [decide_eq_true rfl]
  rfl

theorem symGraphData_toGraph_adj (Γ : GraphData) (i j : Fin Γ.N) :
    (symGraphData Γ).toGraph.Adj i j ↔ Γ.toGraph.Adj i j := by
  simp only [GraphData.toGraph, symGraphData, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.or_eq_true]
  constructor
  · rintro ⟨hne, ⟨-, h1 | h2⟩ | ⟨-, h1 | h2⟩⟩
    · exact ⟨hne, Or.inl h1⟩
    · exact ⟨hne, Or.inr h2⟩
    · exact ⟨hne, Or.inr h1⟩
    · exact ⟨hne, Or.inl h2⟩
  · rintro ⟨hne, h1 | h2⟩
    · exact ⟨hne, Or.inl ⟨hne, Or.inl h1⟩⟩
    · exact ⟨hne, Or.inl ⟨hne, Or.inr h2⟩⟩

theorem symGraphData_invariant {Γ : GraphData} {G : Subgroup (Perm (Fin Γ.N))}
    (hinv : ∀ g ∈ G, ∀ i j : Fin Γ.N, Γ.toGraph.Adj (g i) (g j) ↔ Γ.toGraph.Adj i j) :
    ∀ g ∈ G, ∀ i j : Fin (symGraphData Γ).N,
      (symGraphData Γ).toGraph.Adj (g i) (g j) ↔ (symGraphData Γ).toGraph.Adj i j := by
  intro g hg i j
  have h1 := symGraphData_toGraph_adj Γ (g i) (g j)
  have h2 := symGraphData_toGraph_adj Γ i j
  exact h1.trans ((hinv g hg i j).trans h2.symm)

/-- Symmetrized orbital graph `Γ_{x₀}` built from `orbitGraphData`. -/
def symOrbitalGraph {n : ℕ} (orb : List (List (Fin 2 ↪ Fin n))) (x₀ : Fin 2 ↪ Fin n) : GraphData :=
  symGraphData (orbitGraphData orb x₀)

theorem symOrbitalGraph_N {n : ℕ} (orb : List (List (Fin 2 ↪ Fin n))) (x₀ : Fin 2 ↪ Fin n) :
    (symOrbitalGraph orb x₀).N = n := rfl

theorem symOrbitalGraph_adj_symm {n : ℕ} (orb : List (List (Fin 2 ↪ Fin n)))
    (x₀ : Fin 2 ↪ Fin n) (i j : Fin (symOrbitalGraph orb x₀).N) :
    (symOrbitalGraph orb x₀).adj i j = (symOrbitalGraph orb x₀).adj j i :=
  symGraphData_adj_symm _ i j

theorem symOrbitalGraph_adj_irrefl {n : ℕ} (orb : List (List (Fin 2 ↪ Fin n)))
    (x₀ : Fin 2 ↪ Fin n) (i : Fin (symOrbitalGraph orb x₀).N) :
    (symOrbitalGraph orb x₀).adj i i = false :=
  symGraphData_adj_irrefl _ i

theorem symOrbitalGraph_toGraph_adj {n : ℕ} (orb : List (List (Fin 2 ↪ Fin n)))
    (x₀ : Fin 2 ↪ Fin n) (i j : Fin n) :
    (symOrbitalGraph orb x₀).toGraph.Adj i j ↔ (orbitGraphData orb x₀).toGraph.Adj i j :=
  symGraphData_toGraph_adj (orbitGraphData orb x₀) i j

theorem symOrbitalGraph_invariant {n : ℕ} {G : Subgroup (Perm (Fin n))}
    {orb : List (List (Fin 2 ↪ Fin n))}
    (horb : ∀ x y : Fin 2 ↪ Fin n,
      (∃ B ∈ orb, x ∈ B ∧ y ∈ B) ↔ ∃ π ∈ G, x.trans π.toEmbedding = y)
    (x₀ : Fin 2 ↪ Fin n) :
    ∀ g ∈ G, ∀ i j : Fin (symOrbitalGraph orb x₀).N,
      (symOrbitalGraph orb x₀).toGraph.Adj (g i) (g j) ↔
        (symOrbitalGraph orb x₀).toGraph.Adj i j :=
  @symGraphData_invariant (orbitGraphData orb x₀) G (orbitGraph_invariant (G := G) horb x₀)

theorem symOrbitalGraph_adj_iff {n : ℕ} {G : Subgroup (Perm (Fin n))}
    {orb : List (List (Fin 2 ↪ Fin n))}
    (horb : ∀ x y : Fin 2 ↪ Fin n,
      (∃ B ∈ orb, x ∈ B ∧ y ∈ B) ↔ ∃ π ∈ G, x.trans π.toEmbedding = y)
    (x₀ : Fin 2 ↪ Fin n) (i j : Fin n) :
    (symOrbitalGraph orb x₀).toGraph.Adj i j ↔
      (∃ π ∈ G, π (x₀ 0) = i ∧ π (x₀ 1) = j) ∨
        (∃ π ∈ G, π (x₀ 0) = j ∧ π (x₀ 1) = i) := by
  rw [symOrbitalGraph_toGraph_adj, orbitGraph_adj]
  constructor
  · rintro ⟨h, h1 | h2⟩
    · obtain ⟨π, hπ, hπe⟩ := (horb x₀ (pairEmb i j h)).1 h1
      refine Or.inl ⟨π, hπ, ?_, ?_⟩
      · exact congrArg (fun e : Fin 2 ↪ Fin n => e 0) hπe
      · exact congrArg (fun e : Fin 2 ↪ Fin n => e 1) hπe
    · obtain ⟨π, hπ, hπe⟩ := (horb x₀ (pairEmb j i (Ne.symm h))).1 h2
      refine Or.inr ⟨π, hπ, ?_, ?_⟩
      · exact congrArg (fun e : Fin 2 ↪ Fin n => e 0) hπe
      · exact congrArg (fun e : Fin 2 ↪ Fin n => e 1) hπe
  · rintro (⟨π, hπ, h0, h1⟩ | ⟨π, hπ, h0, h1⟩)
    · have hne : i ≠ j := by
        intro heq
        apply (show (0 : Fin 2) ≠ 1 by decide)
        exact x₀.injective (π.injective (by rw [h0, h1, heq]))
      refine ⟨hne, Or.inl ((horb x₀ (pairEmb i j hne)).2 ⟨π, hπ, ?_⟩)⟩
      ext a
      fin_cases a <;> simp [h0, h1]
    · have hne : i ≠ j := by
        intro heq
        apply (show (0 : Fin 2) ≠ 1 by decide)
        exact x₀.injective (π.injective (by rw [h0, h1, heq]))
      refine ⟨hne, Or.inr ((horb x₀ (pairEmb j i (Ne.symm hne))).2 ⟨π, hπ, ?_⟩)⟩
      ext a
      fin_cases a <;> simp [h0, h1]

/-- Compute all symmetrized 2-orbital graphs (one per nonempty orbit of `tupleOrbFastP f a 2`).

Uncharged local steps:
* those of `tupleOrbFastP`, extracting head representatives `reps := orb.filterMap List.head?`,
  and forming the adjacency closures `symOrbitalGraph orb x₀` (`O(|reps| · n²)` evaluations, charged
  by `stepsLinP`). -/
def symOrbitalGraphsP (f : ℤ[X]) (a : List (ℚ × ℚ)) : GProg (List GraphData) := do
  let orb ← tupleOrbFastP f a 2
  let reps := orb.filterMap List.head?
  stepsLinP ((reps.length + 1) * (f.natDegree * f.natDegree + 1))
  pure (reps.map (symOrbitalGraph orb))

theorem symOrbitalGraphsP_spec {O : GOracle} (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {ℓ : Labelling f} (hg : GoodInput f a ℓ) :
    let out := (symOrbitalGraphsP f a).run O
    (∀ Γ ∈ out,
      ∃ hN : Γ.N = f.natDegree,
      (∀ i j : Fin Γ.N, Γ.adj i j = Γ.adj j i) ∧
      (∀ i : Fin Γ.N, Γ.adj i i = false) ∧
      (∀ g ∈ GalLab f ℓ, ∀ i j : Fin f.natDegree,
        Γ.toGraph.Adj (finCongr hN.symm (g i)) (finCongr hN.symm (g j)) ↔
          Γ.toGraph.Adj (finCongr hN.symm i) (finCongr hN.symm j)) ∧
      (∃ x₀ : Fin 2 ↪ Fin f.natDegree, ∀ i j : Fin f.natDegree,
        Γ.toGraph.Adj (finCongr hN.symm i) (finCongr hN.symm j) ↔
          (∃ π ∈ GalLab f ℓ, π (x₀ 0) = i ∧ π (x₀ 1) = j) ∨
            (∃ π ∈ GalLab f ℓ, π (x₀ 0) = j ∧ π (x₀ 1) = i))) ∧
    (∀ x₀ : Fin 2 ↪ Fin f.natDegree, ∃ Γ ∈ out,
      ∃ hN : Γ.N = f.natDegree,
      (∀ i j : Fin Γ.N, Γ.adj i j = Γ.adj j i) ∧
      (∀ i : Fin Γ.N, Γ.adj i i = false) ∧
      ∀ i j : Fin f.natDegree,
        Γ.toGraph.Adj (finCongr hN.symm i) (finCongr hN.symm j) ↔
          (∃ π ∈ GalLab f ℓ, π (x₀ 0) = i ∧ π (x₀ 1) = j) ∨
            (∃ π ∈ GalLab f ℓ, π (x₀ 0) = j ∧ π (x₀ 1) = i)) := by
  obtain ⟨hcov, horb⟩ := tupleOrbFastP_spec hO hg 2
  set orb := (tupleOrbFastP f a 2).run O
  constructor
  · intro Γ hΓ
    simp only [symOrbitalGraphsP, Prog.run_bind, Prog.run_pure', List.mem_map,
      List.mem_filterMap] at hΓ
    obtain ⟨x₀, -, rfl⟩ := hΓ
    refine ⟨rfl, symOrbitalGraph_adj_symm _ x₀, symOrbitalGraph_adj_irrefl _ x₀,
      symOrbitalGraph_invariant (G := GalLab f ℓ) horb x₀, x₀, fun i j => ?_⟩
    exact symOrbitalGraph_adj_iff horb x₀ i j
  · intro x₀
    obtain ⟨B, hB, hx₀⟩ := hcov x₀
    cases hB_eq : B with
    | nil => rw [hB_eq] at hx₀; cases hx₀
    | cons r₀ rs =>
      have hr₀_mem : r₀ ∈ B := by rw [hB_eq]; exact List.mem_cons_self
      have hr₀_reps : r₀ ∈ orb.filterMap List.head? := by
        rw [List.mem_filterMap]
        exact ⟨B, hB, by simp [hB_eq]⟩
      have hΓ_mem : symOrbitalGraph orb r₀ ∈ (symOrbitalGraphsP f a).run O := by
        simp only [symOrbitalGraphsP, Prog.run_bind, Prog.run_pure']
        exact List.mem_map_of_mem hr₀_reps
      obtain ⟨π₀, hπ₀, hrx⟩ := (horb r₀ x₀).1 ⟨B, hB, hr₀_mem, hx₀⟩
      refine ⟨symOrbitalGraph orb r₀, hΓ_mem, rfl, symOrbitalGraph_adj_symm _ r₀,
        symOrbitalGraph_adj_irrefl _ r₀, fun i j => ?_⟩
      change (symOrbitalGraph orb r₀).toGraph.Adj i j ↔ _
      rw [symOrbitalGraph_adj_iff horb r₀ i j]
      have hsub : ∀ a b : Fin f.natDegree,
          (∃ π ∈ GalLab f ℓ, π (r₀ 0) = a ∧ π (r₀ 1) = b) ↔
            (∃ π ∈ GalLab f ℓ, π (x₀ 0) = a ∧ π (x₀ 1) = b) := by
        intro a b
        have h0 : π₀ (r₀ 0) = x₀ 0 := congrArg (fun e : Fin 2 ↪ Fin f.natDegree => e 0) hrx
        have h1 : π₀ (r₀ 1) = x₀ 1 := congrArg (fun e : Fin 2 ↪ Fin f.natDegree => e 1) hrx
        constructor
        · rintro ⟨π, hπ, ha, hb⟩
          refine ⟨π * π₀⁻¹, (GalLab f ℓ).mul_mem hπ ((GalLab f ℓ).inv_mem hπ₀), ?_, ?_⟩
          · simp [← h0, ha]
          · simp [← h1, hb]
        · rintro ⟨π, hπ, ha, hb⟩
          refine ⟨π * π₀, (GalLab f ℓ).mul_mem hπ hπ₀, ?_, ?_⟩
          · simp [h0, ha]
          · simp [h1, hb]
      exact or_congr (hsub i j) (hsub j i)

theorem length_filterMap_head_le_sum {α : Type*} (l : List (List α)) :
    (l.filterMap List.head?).length ≤ (l.map List.length).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    cases b with
    | nil =>
      change (l.filterMap List.head?).length ≤ 0 + (l.map List.length).sum
      omega
    | cons x xs =>
      change (l.filterMap List.head?).length + 1 ≤ xs.length + 1 + (l.map List.length).sum
      omega

theorem symOrbitalGraphsP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a,
      (symOrbitalGraphsP f a).cost O ≤ K * (f.natDegree ^ 2 + inSize f a + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := tupleOrbFastP_cost hO hA 2
  obtain ⟨K₂, hK₂⟩ := tupleOrbFastP_size hO hA 2
  obtain ⟨K₀, hK₀⟩ := hO.cost
  let B : ℕ → ℕ := fun X =>
    K₁ * (X + 2) ^ K₁ + (K₂ * (X + 2) ^ K₂ + 1) * (X + 1) * (K₀ * 3 ^ K₀)
  have hB : PolyB B :=
    polyB_add (polyB_mul (polyB_const K₁) (polyB_pow (polyB_add polyB_id (polyB_const 2)) K₁))
      (polyB_mul
        (polyB_mul (polyB_add (polyB_mul (polyB_const K₂)
          (polyB_pow (polyB_add polyB_id (polyB_const 2)) K₂)) (polyB_const 1))
          (polyB_add polyB_id (polyB_const 1)))
        (polyB_const (K₀ * 3 ^ K₀)))
  obtain ⟨K, hK⟩ := hB
  refine ⟨K, fun f a => le_trans ?_ (hK (f.natDegree ^ 2 + inSize f a))⟩
  set X := f.natDegree ^ 2 + inSize f a
  simp only [symOrbitalGraphsP, Prog.cost_bind, Prog.cost_pure', add_zero]
  have hc1 : (tupleOrbFastP f a 2).cost O ≤ K₁ * (X + 2) ^ K₁ := hK₁ f a
  have hnd : f.natDegree * f.natDegree + 1 ≤ X + 1 := by
    have : f.natDegree * f.natDegree = f.natDegree ^ 2 := by ring
    omega
  have hreps : (((tupleOrbFastP f a 2).run O).filterMap List.head?).length ≤
      K₂ * (X + 2) ^ K₂ :=
    (length_filterMap_head_le_sum _).trans (hK₂ f a)
  have hstep : (stepsLinP (((((tupleOrbFastP f a 2).run O).filterMap List.head?).length + 1) *
      (f.natDegree * f.natDegree + 1))).cost O ≤
      (K₂ * (X + 2) ^ K₂ + 1) * (X + 1) * (K₀ * 3 ^ K₀) :=
    (cost_stepsLinP hK₀ _).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.add_le_add_right hreps 1) hnd))
  exact Nat.add_le_add hc1 hstep

/-- FHS Cartesian factorization query wrapper.

Uncharged local steps: none (direct wrapper around `askFHS`). -/
def cartesianFactorP (Γ : GraphData) : GProg (FHSOut Γ.N) := askFHS Γ

theorem run_cartesianFactorP (O : GOracle) (Γ : GraphData) :
    (cartesianFactorP Γ).run O = ansFHS O Γ := run_askFHS O Γ

theorem cost_cartesianFactorP (O : GOracle) (Γ : GraphData) :
    (cartesianFactorP Γ).cost O = O.cost (.cartesianFactor Γ) := cost_askFHS O Γ

theorem cost_cartesianFactorP_polyB {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ Γ : GraphData, (cartesianFactorP Γ).cost O ≤ K * (Γ.N + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hB : PolyB fun X => K₀ * (X * X + 1 + 2) ^ K₀ :=
    polyB_mul (polyB_const K₀)
      (polyB_pow (polyB_add (polyB_add (polyB_mul polyB_id polyB_id) (polyB_const 1))
        (polyB_const 2)) K₀)
  obtain ⟨K, hK⟩ := hB
  refine ⟨K, fun Γ => le_trans ?_ (hK Γ.N)⟩
  rw [cost_cartesianFactorP]
  exact hK₀ (.cartesianFactor Γ)

/-- Compute a `ProductStructure Γ.toGraph` via `askFHS` and `structOfC`.

Uncharged local steps:
* `structOfC Γ out` (`CoordOK` coordinate/adjacency checks and `johnsonRecognize` on each prime
  factor, scaling with `O(Γ.N^4)` on valid connected `FHSSpec` inputs, charged by
  `stepsLinP (Γ.N ^ 4 + 1)`; note `ansSize (.cartesianFactor _) = 1` leaves `out.s` unconstrained
  on arbitrary disconnected inputs as in `CameronGalois/BranchProg.lean`'s `repStruct`). -/
def fhsProductStructureP (Γ : GraphData) : GProg (Option (ProductStructure Γ.toGraph)) := do
  let out ← askFHS Γ
  stepsLinP (Γ.N ^ 4 + 1)
  pure (structOfC Γ out)

theorem fhsProductStructureP_sound {O : GOracle} {Γ : GraphData}
    {S : ProductStructure Γ.toGraph}
    (h : (fhsProductStructureP Γ).run O = some S) :
    2 * S.k < S.m ∧ 1 ≤ S.k ∧ 5 ≤ S.m ∧ (S.k, S.r) ≠ (1, 1) ∧ 0 < S.r := by
  simp only [fhsProductStructureP, Prog.run_bind, run_askFHS, Prog.run_pure'] at h
  exact structOfC_sound h

theorem fhsProductStructureP_cost {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ Γ : GraphData, (fhsProductStructureP Γ).cost O ≤ K * (Γ.N + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := cost_cartesianFactorP_polyB hO
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hB : PolyB fun X =>
      K₁ * (X + 2) ^ K₁ + (X ^ 4 + 1) * (K₀ * 3 ^ K₀) :=
    polyB_add (polyB_mul (polyB_const K₁) (polyB_pow (polyB_add polyB_id (polyB_const 2)) K₁))
      (polyB_mul (polyB_add (polyB_pow polyB_id 4) (polyB_const 1))
        (polyB_const (K₀ * 3 ^ K₀)))
  obtain ⟨K, hK⟩ := hB
  refine ⟨K, fun Γ => le_trans ?_ (hK Γ.N)⟩
  simp only [fhsProductStructureP, Prog.cost_bind, Prog.cost_pure', add_zero]
  exact Nat.add_le_add (hK₁ Γ) (cost_stepsLinP hK₀ _)

/-- Wrapper for `Core.stabOrbP` (orbits of pointwise stabilizer of `0, …, t-1`).

Uncharged local steps: those of `Core.stabOrbP`. -/
def stabOrbWrapP (f : ℤ[X]) (a : List (ℚ × ℚ)) (t : ℕ) : GProg (List (List ℕ)) :=
  Core.stabOrbP f a t

theorem stabOrbWrapP_spec {O : GOracle} (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {ℓ : Labelling f} (hg : GoodInput f a ℓ) {t : ℕ} (ht : t ≤ f.natDegree) :
    let out := (stabOrbWrapP f a t).run O
    (∀ B ∈ out, ∀ x ∈ B, t ≤ x ∧ x < f.natDegree) ∧
      (∀ i : Fin f.natDegree, t ≤ (i : ℕ) → ∃ B ∈ out, (i : ℕ) ∈ B) ∧
      ∀ i j : Fin f.natDegree, t ≤ (i : ℕ) → t ≤ (j : ℕ) →
        ((∃ B ∈ out, (i : ℕ) ∈ B ∧ (j : ℕ) ∈ B) ↔
          ∃ π ∈ GalLab f ℓ, (∀ k : Fin f.natDegree, (k : ℕ) < t → π k = k) ∧ π i = j) :=
  Core.stabOrb_spec hO hg ht

theorem stabOrbWrapP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) (t : ℕ) :
    ∃ K : ℕ, ∀ f a, (stabOrbWrapP f a t).cost O ≤ K * (f.natDegree ^ t + inSize f a + 2) ^ K :=
  Core.stabOrb_cost hO hA t

/-- Wrapper for `Core.setOrbP` (orbits on `t`-sets).

Uncharged local steps: those of `Core.setOrbP`. -/
def setOrbWrapP (f : ℤ[X]) (a : List (ℚ × ℚ)) (t : ℕ) :
    GProg (List (List (Finset (Fin f.natDegree)))) :=
  Core.setOrbP f a t

theorem setOrbWrapP_spec {O : GOracle} (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {ℓ : Labelling f} (hg : GoodInput f a ℓ) (t : ℕ) :
    let out := (setOrbWrapP f a t).run O
    (∀ B ∈ out, ∀ S ∈ B, S.card = t) ∧
      (∀ S : Finset (Fin f.natDegree), S.card = t → ∃ B ∈ out, S ∈ B) ∧
      ∀ S T : Finset (Fin f.natDegree), S.card = t → T.card = t →
        ((∃ B ∈ out, S ∈ B ∧ T ∈ B) ↔ ∃ π ∈ GalLab f ℓ, S.map π.toEmbedding = T) :=
  Core.setOrb_spec hO hg t

theorem setOrbWrapP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) (t : ℕ) :
    ∃ K : ℕ, ∀ f a, (setOrbWrapP f a t).cost O ≤ K * (f.natDegree ^ t + inSize f a + 2) ^ K :=
  Core.setOrb_cost hO hA t

/-- Bounded `t`-tuple orbit wrapper (`t ≤ 6`) delegating to `tupleOrbFastP`.

Uncharged local steps: those of `tupleOrbFastP`. -/
def tupleOrbBoundedP (f : ℤ[X]) (a : List (ℚ × ℚ)) (t : ℕ) (_ht : t ≤ 6) :
    GProg (List (List (Fin t ↪ Fin f.natDegree))) :=
  tupleOrbFastP f a t

theorem tupleOrbBoundedP_spec {O : GOracle} (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {ℓ : Labelling f} (hg : GoodInput f a ℓ) (t : ℕ) (ht : t ≤ 6) :
    let out := (tupleOrbBoundedP f a t ht).run O
    (∀ x : Fin t ↪ Fin f.natDegree, ∃ B ∈ out, x ∈ B) ∧
      ∀ x y : Fin t ↪ Fin f.natDegree,
        ((∃ B ∈ out, x ∈ B ∧ y ∈ B) ↔ ∃ π ∈ GalLab f ℓ, x.trans π.toEmbedding = y) :=
  tupleOrbFastP_spec hO hg t

theorem tupleOrbBoundedP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    (t : ℕ) (ht : t ≤ 6) :
    ∃ K : ℕ, ∀ f a, (tupleOrbBoundedP f a t ht).cost O ≤
      K * (f.natDegree ^ 6 + inSize f a + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := tupleOrbFastP_cost hO hA t
  have hB : PolyB fun X => K₁ * (X + 3) ^ K₁ :=
    polyB_mul (polyB_const K₁) (polyB_pow (polyB_add polyB_id (polyB_const 3)) K₁)
  obtain ⟨K, hK⟩ := hB
  refine ⟨K, fun f a => le_trans ?_ (hK (f.natDegree ^ 6 + inSize f a))⟩
  have hp : f.natDegree ^ t ≤ f.natDegree ^ 6 + 1 := by
    by_cases h0 : f.natDegree = 0
    · rw [h0]; cases t <;> simp
    · exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero h0) ht).trans (Nat.le_succ _)
  refine (hK₁ f a).trans (Nat.mul_le_mul_left K₁ (Nat.pow_le_pow_left (by omega) K₁))

/-! ### Part 4B: Connected components, partition joins, and `t`-tuple orbital graphs (`t ≤ 3`) -/

theorem getD_ofFn {α : Type*} {N : ℕ} (f : Fin N → α) (i : Fin N) (d : α) :
    (Array.ofFn f).getD i.1 d = f i := by
  simp [Array.getD]

/-- Symmetrized Boolean adjacency matrix of size `N × N`. -/
def symAdjMat (N : ℕ) (adj : Fin N → Fin N → Bool) : Array (Array Bool) :=
  Array.ofFn fun i : Fin N => Array.ofFn fun j : Fin N => adj i j || adj j i

/-- One materialized BFS-matrix reachability step on `Fin N`. -/
def reachStepArr (N : ℕ) (adjMat : Array (Array Bool)) (R : Array (Array Bool)) :
    Array (Array Bool) :=
  Array.ofFn fun i : Fin N =>
    let rowI := R.getD i.1 #[]
    let active := (List.finRange N).filter fun u => rowI.getD u.1 false
    Array.ofFn fun j : Fin N =>
      rowI.getD j.1 false ||
        active.any fun u => (adjMat.getD u.1 #[]).getD j.1 false

def reachMatArrAux (N : ℕ) (adjMat : Array (Array Bool)) : ℕ → Array (Array Bool)
  | 0 => Array.ofFn fun i : Fin N => Array.ofFn fun j : Fin N =>
      decide (i = j) || (adjMat.getD i.1 #[]).getD j.1 false
  | k + 1 => reachStepArr N adjMat (reachMatArrAux N adjMat k)

def reachMatArr (N : ℕ) (adj : Fin N → Fin N → Bool) (k : ℕ) : Array (Array Bool) :=
  reachMatArrAux N (symAdjMat N adj) k

/-- Pure specification of one reachability step (proof-only). -/
def reachStep (N : ℕ) (adj : Fin N → Fin N → Bool) (R : Fin N → Fin N → Bool)
    (i j : Fin N) : Bool :=
  R i j || (List.finRange N).any fun u => R i u && (adj u j || adj j u)

/-- Pure `k`-step reachability relation (proof-only). -/
def reachMatSpec (N : ℕ) (adj : Fin N → Fin N → Bool) : ℕ → Fin N → Fin N → Bool
  | 0 => fun i j => decide (i = j) || adj i j || adj j i
  | k + 1 => reachStep N adj (reachMatSpec N adj k)

/-- Materialized `k`-step Boolean reachability matrix entry on `Fin N`. -/
def reachMat (N : ℕ) (adj : Fin N → Fin N → Bool) (k : ℕ) (i j : Fin N) : Bool :=
  ((reachMatArr N adj k).getD i.1 #[]).getD j.1 false

theorem symAdjMat_getD (N : ℕ) (adj : Fin N → Fin N → Bool) (i j : Fin N) :
    ((symAdjMat N adj).getD i.1 #[]).getD j.1 false = (adj i j || adj j i) := by
  simp [symAdjMat]

theorem reachStepArr_getD (N : ℕ) (adjMat R : Array (Array Bool)) (i j : Fin N) :
    ((reachStepArr N adjMat R).getD i.1 #[]).getD j.1 false =
      ((R.getD i.1 #[]).getD j.1 false ||
        (List.finRange N).any fun u =>
          (R.getD i.1 #[]).getD u.1 false && (adjMat.getD u.1 #[]).getD j.1 false) := by
  unfold reachStepArr
  rw [getD_ofFn, getD_ofFn]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true]

theorem reachMat_eq_spec (N : ℕ) (adj : Fin N → Fin N → Bool) :
    ∀ k (i j : Fin N), reachMat N adj k i j = reachMatSpec N adj k i j
  | 0, i, j => by
    simp [reachMat, reachMatArr, reachMatArrAux, reachMatSpec, symAdjMat, Bool.or_assoc]
  | k + 1, i, j => by
    have ih := reachMat_eq_spec N adj k
    simp only [reachMat, reachMatArr, reachMatArrAux] at ih ⊢
    rw [reachStepArr_getD]
    simp only [reachMatSpec, reachStep, symAdjMat_getD]
    congr 1
    · exact ih i j
    · refine congrArg (List.any (List.finRange N)) (funext fun u => ?_)
      rw [ih i u]

theorem reachMat_refl (N : ℕ) (adj : Fin N → Fin N → Bool) :
    ∀ k (i : Fin N), reachMat N adj k i i = true
  | 0, i => by simp [reachMat_eq_spec, reachMatSpec]
  | k + 1, i => by
    have ih := reachMat_refl N adj k i
    simp only [reachMat_eq_spec] at ih ⊢
    simp [reachMatSpec, reachStep, ih]

theorem reachMat_mono {N : ℕ} {adj : Fin N → Fin N → Bool} {k : ℕ} {i j : Fin N}
    (h : reachMat N adj k i j = true) : reachMat N adj (k + 1) i j = true := by
  simp only [reachMat_eq_spec] at h ⊢
  simp [reachMatSpec, reachStep, h]

theorem reachMat_mono_le {N : ℕ} {adj : Fin N → Fin N → Bool} {k m : ℕ} (hkm : k ≤ m)
    {i j : Fin N} (h : reachMat N adj k i j = true) : reachMat N adj m i j = true := by
  induction m with
  | zero =>
    have : k = 0 := by omega
    subst this; exact h
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hkm with hlt | rfl
    · exact reachMat_mono (ih (by omega))
    · exact h

theorem reachMat_to_reachable (Γ : GraphData) :
    ∀ k (i j : Fin Γ.N), reachMat Γ.N Γ.adj k i j = true → Γ.toGraph.Reachable i j := by
  intro k
  induction k with
  | zero =>
    intro i j h
    simp only [reachMat_eq_spec, reachMatSpec, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (rfl | hij) | hji
    · exact SimpleGraph.Reachable.refl i
    · by_cases heq : i = j
      · subst heq; exact SimpleGraph.Reachable.refl i
      · exact SimpleGraph.Adj.reachable ⟨heq, Or.inl hij⟩
    · by_cases heq : i = j
      · subst heq; exact SimpleGraph.Reachable.refl i
      · exact SimpleGraph.Adj.reachable ⟨heq, Or.inr hji⟩
  | succ k ih =>
    intro i j h
    simp only [reachMat_eq_spec, reachMatSpec, reachStep, Bool.or_eq_true, List.any_eq_true,
      Bool.and_eq_true] at h
    rcases h with h | ⟨u, -, hru, hstep⟩
    · exact ih i j ((reachMat_eq_spec Γ.N Γ.adj k i j).symm ▸ h)
    · have r1 := ih i u ((reachMat_eq_spec Γ.N Γ.adj k i u).symm ▸ hru)
      by_cases hue : u = j
      · subst hue; exact r1
      · exact r1.trans (SimpleGraph.Adj.reachable ⟨hue, hstep⟩)

theorem reachable_to_reachMat (Γ : GraphData) {i j : Fin Γ.N} (h : Γ.toGraph.Reachable i j) :
    ∃ k, reachMat Γ.N Γ.adj k i j = true := by
  have step_right : ∀ {m : ℕ} {u v w : Fin Γ.N},
      reachMat Γ.N Γ.adj m u v = true → Γ.toGraph.Adj v w →
      reachMat Γ.N Γ.adj (m + 1) u w = true := by
    intro m u v w huv hvw
    simp only [reachMat_eq_spec, reachMatSpec, reachStep, Bool.or_eq_true, List.any_eq_true,
      Bool.and_eq_true] at huv ⊢
    refine Or.inr ⟨v, List.mem_finRange v, huv, ?_⟩
    rcases hvw with ⟨_, h1 | h2⟩
    · simp [h1]
    · simp [h2]
  have aux : ∀ {a b : Fin Γ.N} (w : Γ.toGraph.Walk a b) (m : ℕ) (u : Fin Γ.N),
      reachMat Γ.N Γ.adj m u a = true → ∃ k, reachMat Γ.N Γ.adj k u b = true := by
    intro a b w
    induction w with
    | nil => intro m u hmu; exact ⟨m, hmu⟩
    | cons huv _ ih => intro m u hmu; exact ih (m + 1) u (step_right hmu huv)
  obtain ⟨w⟩ := h
  exact aux w 0 i (reachMat_refl Γ.N Γ.adj 0 i)

theorem reachMat_stabilize (N : ℕ) (adj : Fin N → Fin N → Bool) (i : Fin N) (k : ℕ)
    (hstab : ∀ j : Fin N, reachMat N adj (k + 1) i j = reachMat N adj k i j) :
    ∀ m (j : Fin N), reachMat N adj (k + m) i j = reachMat N adj k i j
  | 0, j => rfl
  | m + 1, j => by
    have ih := reachMat_stabilize N adj i k hstab m
    have hstab' : ∀ j : Fin N, reachMatSpec N adj (k + 1) i j = reachMatSpec N adj k i j := fun j => by
      simpa only [reachMat_eq_spec] using hstab j
    have ih' : ∀ j : Fin N, reachMatSpec N adj (k + m) i j = reachMatSpec N adj k i j := fun j => by
      simpa only [reachMat_eq_spec] using ih j
    simp only [reachMat_eq_spec]
    show reachStep N adj (reachMatSpec N adj (k + m)) i j = reachMatSpec N adj k i j
    rw [← hstab' j]
    simp only [reachMatSpec, reachStep]
    congr 1
    · exact ih' j
    · refine congrArg (List.any (List.finRange N)) (funext fun u => ?_)
      rw [ih' u]

theorem reachMat_all_le_N (N : ℕ) (adj : Fin N → Fin N → Bool) (i : Fin N) :
    ∀ m (j : Fin N), reachMat N adj m i j = true → reachMat N adj N i j = true := by
  let S : ℕ → Finset (Fin N) := fun k => Finset.univ.filter fun j => reachMat N adj k i j = true
  have hsub : ∀ k, S k ⊆ S (k + 1) := fun k j hj => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact reachMat_mono hj
  have hstab_exists : ∃ k ≤ N, S (k + 1) = S k := by
    by_contra hnone
    push Not at hnone
    have hlt : ∀ k ≤ N, (S k).card < (S (k + 1)).card := fun k hk =>
      Finset.card_lt_card (ssubset_iff_subset_ne.2 ⟨hsub k, fun h => hnone k hk h.symm⟩)
    have hlb : ∀ k ≤ N + 1, k ≤ (S k).card := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        have hk' := ih (by omega)
        have hinc := hlt k (by omega)
        omega
    have hcard : N + 1 ≤ (S (N + 1)).card := hlb (N + 1) le_rfl
    have hle : (S (N + 1)).card ≤ N := by
      simpa using (Finset.card_filter_le (Finset.univ : Finset (Fin N)) _)
    omega
  obtain ⟨k, hkN, hSk⟩ := hstab_exists
  have hstab : ∀ j : Fin N, reachMat N adj (k + 1) i j = reachMat N adj k i j := by
    intro j
    have hmem : j ∈ S (k + 1) ↔ j ∈ S k := by rw [hSk]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact Bool.eq_iff_iff.2 hmem
  intro m j hm
  by_cases hmk : m ≤ k
  · exact reachMat_mono_le (hmk.trans hkN) hm
  · have hm' : m = k + (m - k) := by omega
    rw [hm', reachMat_stabilize N adj i k hstab] at hm
    exact reachMat_mono_le hkN hm

theorem reachMat_N_iff (Γ : GraphData) (i j : Fin Γ.N) :
    reachMat Γ.N Γ.adj Γ.N i j = true ↔ Γ.toGraph.Reachable i j :=
  ⟨reachMat_to_reachable Γ Γ.N i j, fun h =>
    let ⟨k, hk⟩ := reachable_to_reachMat Γ h
    reachMat_all_le_N Γ.N Γ.adj i k j hk⟩

/-- Initial Boolean matrix for Floyd-Warshall on `Fin N`: reflexive and symmetric adjacency. -/
def fwInit (N : ℕ) (adj : Fin N → Fin N → Bool) : Array (Array Bool) :=
  Array.ofFn fun i : Fin N =>
    Array.ofFn fun j : Fin N => decide (i = j) || adj i j || adj j i

/-- One Floyd-Warshall pivot step through vertex `u : Fin N`. -/
def fwStep (N : ℕ) (u : Fin N) (R : Array (Array Bool)) : Array (Array Bool) :=
  let rowU := R.getD u.1 #[]
  Array.ofFn fun i : Fin N =>
    let rowI := R.getD i.1 #[]
    if rowI.getD u.1 false then
      Array.ofFn fun j : Fin N => rowI.getD j.1 false || rowU.getD j.1 false
    else
      rowI

/-- Floyd-Warshall loop over pivots `0, 1, ..., k - 1`. -/
def fwLoop (N : ℕ) (adj : Fin N → Fin N → Bool) : (k : ℕ) → k ≤ N → Array (Array Bool)
  | 0, _ => fwInit N adj
  | k + 1, hk => fwStep N ⟨k, hk⟩ (fwLoop N adj k (Nat.le_of_lt hk))

/-- Materialized all-pairs reachability table via Floyd-Warshall (`O(N^3)` worst case, `O(N^2)` sparse). -/
def fwTable (N : ℕ) (adj : Fin N → Fin N → Bool) : Array (Array Bool) :=
  fwLoop N adj N le_rfl

theorem fwInit_getD (N : ℕ) (adj : Fin N → Fin N → Bool) (i j : Fin N) :
    ((fwInit N adj).getD i.1 #[]).getD j.1 false = (decide (i = j) || adj i j || adj j i) := by
  simp [fwInit]

theorem fwStep_getD (N : ℕ) (u : Fin N) (R : Array (Array Bool)) (i j : Fin N) :
    ((fwStep N u R).getD i.1 #[]).getD j.1 false =
      ((R.getD i.1 #[]).getD j.1 false ||
        ((R.getD i.1 #[]).getD u.1 false && (R.getD u.1 #[]).getD j.1 false)) := by
  unfold fwStep
  rw [getD_ofFn]
  dsimp only
  split_ifs with h
  · rw [getD_ofFn, h]
    simp only [Bool.true_and]
  · have hf : (R.getD i.1 #[]).getD u.1 false = false := Bool.eq_false_iff.2 h
    rw [hf]
    simp only [Bool.false_and, Bool.or_false]

/-- `ReachVia N adj k i j` holds iff there is a `toGraph` walk from `i` to `j` whose internal
vertices all have index `< k`. -/
def ReachVia (N : ℕ) (adj : Fin N → Fin N → Bool) : ℕ → Fin N → Fin N → Prop
  | 0, i, j => i = j ∨ (⟨N, adj⟩ : GraphData).toGraph.Adj i j
  | k + 1, i, j => ReachVia N adj k i j ∨
      (∃ hk : k < N, ReachVia N adj k i ⟨k, hk⟩ ∧ ReachVia N adj k ⟨k, hk⟩ j)

theorem fwLoop_getD (N : ℕ) (adj : Fin N → Fin N → Bool) :
    ∀ (k : ℕ) (hk : k ≤ N) (i j : Fin N),
      ((fwLoop N adj k hk).getD i.1 #[]).getD j.1 false = true ↔ ReachVia N adj k i j
  | 0, _, i, j => by
    rw [fwLoop, fwInit_getD]
    simp only [ReachVia, GraphData.toGraph, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ((rfl | hij) | hji)
      · exact Or.inl rfl
      · by_cases h : i = j
        · exact Or.inl h
        · exact Or.inr ⟨h, Or.inl hij⟩
      · by_cases h : i = j
        · exact Or.inl h
        · exact Or.inr ⟨h, Or.inr hji⟩
    · rintro (rfl | ⟨_, h1 | h2⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
  | k + 1, hk, i, j => by
    rw [fwLoop, fwStep_getD]
    have ih_ij := fwLoop_getD N adj k (Nat.le_of_lt hk) i j
    have ih_ik := fwLoop_getD N adj k (Nat.le_of_lt hk) i ⟨k, hk⟩
    have ih_kj := fwLoop_getD N adj k (Nat.le_of_lt hk) ⟨k, hk⟩ j
    change _ = true ↔ _
    rw [Bool.or_eq_true, Bool.and_eq_true]
    rw [ih_ij]
    have h1 : (((fwLoop N adj k (Nat.le_of_lt hk)).getD i.1 #[]).getD k false = true) ↔
        ReachVia N adj k i ⟨k, hk⟩ := ih_ik
    have h2 : (((fwLoop N adj k (Nat.le_of_lt hk)).getD k #[]).getD j.1 false = true) ↔
        ReachVia N adj k ⟨k, hk⟩ j := ih_kj
    rw [h1, h2]
    constructor
    · rintro (h | ⟨ha, hb⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hk, ha, hb⟩
    · rintro (h | ⟨hk', ha, hb⟩)
      · exact Or.inl h
      · exact Or.inr ⟨ha, hb⟩

theorem reachVia_to_reachable (Γ : GraphData) :
    ∀ (k : ℕ) (i j : Fin Γ.N), ReachVia Γ.N Γ.adj k i j → Γ.toGraph.Reachable i j
  | 0, i, j, h => by
    rcases h with rfl | hadj
    · exact SimpleGraph.Reachable.refl i
    · exact SimpleGraph.Adj.reachable hadj
  | k + 1, i, j, h => by
    rcases h with h | ⟨hk, h1, h2⟩
    · exact reachVia_to_reachable Γ k i j h
    · exact (reachVia_to_reachable Γ k i ⟨k, hk⟩ h1).trans
        (reachVia_to_reachable Γ k ⟨k, hk⟩ j h2)

theorem walk_split_at (Γ : GraphData) :
    ∀ {i j : Fin Γ.N} (w : Γ.toGraph.Walk i j) (x : Fin Γ.N),
      x ∈ w.support → w.support.Nodup →
      ∃ (w₁ : Γ.toGraph.Walk i x) (w₂ : Γ.toGraph.Walk x j),
        w₁.support.Nodup ∧ w₂.support.Nodup ∧
        (∀ v ∈ w₁.support, v ∈ w.support) ∧
        (∀ v ∈ w₂.support, v ∈ w.support) ∧
        (x ≠ j → j ∉ w₁.support) ∧
        (x ≠ i → i ∉ w₂.support)
  | i, _, .nil, x, hx, hnd => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨.nil, .nil, by simp, by simp, fun v hv => by simpa using hv,
      fun v hv => by simpa using hv, fun h => absurd rfl h, fun h => absurd rfl h⟩
  | i, j, .cons hadj w', x, hx, hnd => by
    simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hx hnd
    obtain ⟨hi_nmem, hnd'⟩ := hnd
    by_cases hxi : x = i
    · subst hxi
      refine ⟨.nil, .cons hadj w', by simp, ?_, fun v hv => ?_, fun v hv => hv, ?_, fun h => absurd rfl h⟩
      · simp [hi_nmem, hnd']
      · simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
        subst hv; simp
      · intro hxj
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
        exact Ne.symm hxj
    · have hx' : x ∈ w'.support := by
        rcases hx with rfl | hx'
        · exact absurd rfl hxi
        · exact hx'
      obtain ⟨w₁', w₂', h1_nd, h2_nd, hsub1, hsub2, hj1, hi2⟩ := walk_split_at Γ w' x hx' hnd'
      refine ⟨.cons hadj w₁', w₂', ?_, h2_nd, fun v hv => ?_, fun v hv => ?_, ?_, ?_⟩
      · simp only [SimpleGraph.Walk.support_cons, List.nodup_cons]
        exact ⟨fun hi => hi_nmem (hsub1 i hi), h1_nd⟩
      · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv ⊢
        rcases hv with rfl | hv
        · exact Or.inl rfl
        · exact Or.inr (hsub1 v hv)
      · simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
        exact Or.inr (hsub2 v hv)
      · intro hxj
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
        rintro (rfl | hj')
        · exact hi_nmem w'.end_mem_support
        · exact hj1 hxj hj'
      · intro _ hi2'
        exact hi_nmem (hsub2 i hi2')

theorem walk_to_reachVia (Γ : GraphData) :
    ∀ (k : ℕ) {i j : Fin Γ.N} (w : Γ.toGraph.Walk i j),
      w.support.Nodup →
      (∀ v ∈ w.support, v = i ∨ v = j ∨ v.1 < k) →
      ReachVia Γ.N Γ.adj k i j
  | 0, i, j, w, _, hlt => by
    by_cases hij : i = j
    · exact Or.inl hij
    · cases w with
      | nil => exact absurd rfl hij
      | @cons _ u _ hadj w' =>
        have hu : u ∈ (SimpleGraph.Walk.cons hadj w').support := by simp
        rcases hlt u hu with rfl | rfl | h0
        · exact absurd rfl hadj.ne
        · exact Or.inr hadj
        · omega
  | k + 1, i, j, w, hnd, hlt => by
    by_cases hex : ∃ hk : k < Γ.N, ⟨k, hk⟩ ∈ w.support ∧ ⟨k, hk⟩ ≠ i ∧ ⟨k, hk⟩ ≠ j
    · obtain ⟨hk, hmem, hne_i, hne_j⟩ := hex
      obtain ⟨w₁, w₂, hnd1, hnd2, hsub1, hsub2, hj1, hi2⟩ :=
        walk_split_at Γ w ⟨k, hk⟩ hmem hnd
      have h1 : ∀ v ∈ w₁.support, v = i ∨ v = ⟨k, hk⟩ ∨ v.1 < k := by
        intro v hv
        rcases hlt v (hsub1 v hv) with rfl | rfl | hv_lt
        · exact Or.inl rfl
        · exact absurd hv (hj1 hne_j)
        · by_cases hvk : v = ⟨k, hk⟩
          · exact Or.inr (Or.inl hvk)
          · have hv1 : v.1 ≠ k := fun h => hvk (Fin.ext h)
            exact Or.inr (Or.inr (by omega))
      have h2 : ∀ v ∈ w₂.support, v = ⟨k, hk⟩ ∨ v = j ∨ v.1 < k := by
        intro v hv
        rcases hlt v (hsub2 v hv) with rfl | rfl | hv_lt
        · exact absurd hv (hi2 hne_i)
        · exact Or.inr (Or.inl rfl)
        · by_cases hvk : v = ⟨k, hk⟩
          · exact Or.inl hvk
          · have hv1 : v.1 ≠ k := fun h => hvk (Fin.ext h)
            exact Or.inr (Or.inr (by omega))
      exact Or.inr ⟨hk, walk_to_reachVia Γ k w₁ hnd1 h1, walk_to_reachVia Γ k w₂ hnd2 h2⟩
    · push Not at hex
      refine Or.inl (walk_to_reachVia Γ k w hnd fun v hv => ?_)
      rcases hlt v hv with rfl | rfl | hv_lt
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · by_cases hvi : v = i
        · exact Or.inl hvi
        · by_cases hvj : v = j
          · exact Or.inr (Or.inl hvj)
          · right; right
            by_contra hge
            have hvk : v.1 = k := by omega
            have hk : k < Γ.N := by omega
            have hveq : v = ⟨k, hk⟩ := Fin.ext hvk
            rw [hveq] at hv hvi hvj
            exact hvj (hex hk hv hvi)

theorem fwTable_getD_iff (Γ : GraphData) (i j : Fin Γ.N) :
    ((fwTable Γ.N Γ.adj).getD i.1 #[]).getD j.1 false = true ↔ Γ.toGraph.Reachable i j := by
  rw [fwTable, fwLoop_getD]
  constructor
  · exact reachVia_to_reachable Γ Γ.N i j
  · intro hr
    obtain ⟨w⟩ := hr
    exact walk_to_reachVia Γ Γ.N w.toPath.1 w.toPath.property.support_nodup
      fun v _ => Or.inr (Or.inr v.2)

/-- The connected component of vertex `i` given a materialized reachability table `R`. -/
def compBlockWith (N : ℕ) (R : Array (Array Bool)) (i : Fin N) : List (Fin N) :=
  (List.finRange N).filter fun j => (R.getD i.1 #[]).getD j.1 false

/-- Canonical minimal vertex representatives given a materialized reachability table `R`. -/
def compRepsWith (N : ℕ) (R : Array (Array Bool)) : List (Fin N) :=
  (List.finRange N).filter fun i =>
    (List.finRange N).all fun j => !((R.getD i.1 #[]).getD j.1 false && decide (j.1 < i.1))

/-- The connected component of vertex `i` in `Γ`. -/
def compBlock (Γ : GraphData) (i : Fin Γ.N) : List (Fin Γ.N) :=
  compBlockWith Γ.N (fwTable Γ.N Γ.adj) i

/-- Canonical minimal vertex representatives of the connected components of `Γ`. -/
def compReps (Γ : GraphData) : List (Fin Γ.N) :=
  compRepsWith Γ.N (fwTable Γ.N Γ.adj)

/-- Connected components of `Γ` as a partition of `Fin Γ.N` into nonempty `Nodup` lists. -/
def graphComponents (Γ : GraphData) : List (List (Fin Γ.N)) :=
  let R := fwTable Γ.N Γ.adj
  (compRepsWith Γ.N R).map (compBlockWith Γ.N R)

theorem mem_compBlock_iff (Γ : GraphData) (i j : Fin Γ.N) :
    j ∈ compBlock Γ i ↔ Γ.toGraph.Reachable i j := by
  simp only [compBlock, compBlockWith, List.mem_filter, List.mem_finRange, true_and,
    fwTable_getD_iff]

theorem compBlock_nodup (Γ : GraphData) (i : Fin Γ.N) : (compBlock Γ i).Nodup :=
  (List.nodup_finRange _).filter _

theorem mem_compReps_iff (Γ : GraphData) (i : Fin Γ.N) :
    i ∈ compReps Γ ↔ ∀ j : Fin Γ.N, Γ.toGraph.Reachable i j → i.1 ≤ j.1 := by
  simp only [compReps, compRepsWith, List.mem_filter, List.mem_finRange, true_and, List.all_eq_true,
    Bool.not_eq_true']
  constructor
  · intro h j hj
    have hj' := h j trivial
    rw [Bool.and_eq_false_iff] at hj'
    rcases hj' with hreach | hlt
    · exact absurd ((fwTable_getD_iff Γ i j).2 hj) (fun h => by
        change ((fwTable Γ.N Γ.adj).getD i.1 #[]).getD j.1 false = true at h
        rw [hreach] at h; cases h)
    · rw [decide_eq_false_iff_not] at hlt
      omega
  · intro h j _
    rw [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases hr : Γ.toGraph.Reachable i j
    · exact Or.inr (by have := h j hr; omega)
    · left
      cases hrm : ((fwTable Γ.N Γ.adj).getD i.1 #[]).getD j.1 false with
      | false => rfl
      | true => exact absurd ((fwTable_getD_iff Γ i j).1 hrm) hr

theorem graphComponents_eq (Γ : GraphData) :
    graphComponents Γ = (compReps Γ).map (compBlock Γ) := rfl

theorem graphComponents_nonempty (Γ : GraphData) :
    ∀ B ∈ graphComponents Γ, B ≠ [] := by
  intro B hB
  rw [graphComponents_eq] at hB
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hB
  intro hnil
  have hi : i ∈ compBlock Γ i := (mem_compBlock_iff Γ i i).2 (SimpleGraph.Reachable.refl i)
  rw [hnil] at hi
  cases hi

theorem graphComponents_nodup (Γ : GraphData) :
    ∀ B ∈ graphComponents Γ, B.Nodup := by
  intro B hB
  rw [graphComponents_eq] at hB
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hB
  exact compBlock_nodup Γ i

theorem graphComponents_cover (Γ : GraphData) (v : Fin Γ.N) :
    ∃ B ∈ graphComponents Γ, v ∈ B := by
  let S : Finset (Fin Γ.N) := Finset.univ.filter fun u => decide (Γ.toGraph.Reachable v u)
  have hvS : v ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    exact SimpleGraph.Reachable.refl v
  let Sval : Finset ℕ := S.image Fin.val
  have hSval : Sval.Nonempty := ⟨v.1, Finset.mem_image_of_mem _ hvS⟩
  let m := Sval.min' hSval
  have hm_mem : m ∈ Sval := Finset.min'_mem Sval hSval
  obtain ⟨i, hiS, him⟩ := Finset.mem_image.1 hm_mem
  have hvi : Γ.toGraph.Reachable v i := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, decide_eq_true_eq, true_and] at hiS
    exact hiS
  have hirep : i ∈ compReps Γ := by
    rw [mem_compReps_iff]
    intro j hij
    have hvj : Γ.toGraph.Reachable v j := hvi.trans hij
    have hjS : j ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, decide_eq_true_eq, true_and]
      exact hvj
    calc i.1 = m := him
      _ ≤ j.1 := Finset.min'_le Sval j.1 (Finset.mem_image_of_mem _ hjS)
  refine ⟨compBlock Γ i, List.mem_map_of_mem hirep, ?_⟩
  rw [mem_compBlock_iff]
  exact hvi.symm

theorem graphComponents_same_iff (Γ : GraphData) (u v : Fin Γ.N) :
    (∃ B ∈ graphComponents Γ, u ∈ B ∧ v ∈ B) ↔ Γ.toGraph.Reachable u v := by
  constructor
  · rintro ⟨B, hB, hu, hv⟩
    rw [graphComponents_eq] at hB
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hB
    rw [mem_compBlock_iff] at hu hv
    exact hu.symm.trans hv
  · intro huv
    obtain ⟨B, hB, hu⟩ := graphComponents_cover Γ u
    rw [graphComponents_eq] at hB
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hB
    refine ⟨compBlock Γ i, List.mem_map_of_mem hi, hu, ?_⟩
    rw [mem_compBlock_iff] at hu ⊢
    exact hu.trans huv

theorem graphComponents_disjoint (Γ : GraphData) :
    ∀ B₁ ∈ graphComponents Γ, ∀ B₂ ∈ graphComponents Γ, ∀ v : Fin Γ.N,
      v ∈ B₁ → v ∈ B₂ → B₁ = B₂ := by
  rintro _ hB₁ _ hB₂ v hv₁ hv₂
  rw [graphComponents_eq] at hB₁ hB₂
  obtain ⟨i₁, hi₁, rfl⟩ := List.mem_map.1 hB₁
  obtain ⟨i₂, hi₂, rfl⟩ := List.mem_map.1 hB₂
  rw [mem_compBlock_iff] at hv₁ hv₂
  have h12 : Γ.toGraph.Reachable i₁ i₂ := hv₁.trans hv₂.symm
  rw [mem_compReps_iff] at hi₁ hi₂
  have hle1 : i₁.1 ≤ i₂.1 := hi₁ i₂ h12
  have hle2 : i₂.1 ≤ i₁.1 := hi₂ i₁ h12.symm
  have hi_eq : i₁ = i₂ := Fin.ext (by omega)
  subst hi_eq
  rfl

theorem graphComponents_invariant {Γ : GraphData} {G : Subgroup (Perm (Fin Γ.N))}
    (hinv : ∀ g ∈ G, ∀ u v : Fin Γ.N, Γ.toGraph.Adj (g u) (g v) ↔ Γ.toGraph.Adj u v) :
    ∀ g ∈ G, ∀ B ∈ graphComponents Γ, ∃ B' ∈ graphComponents Γ,
      ∀ v : Fin Γ.N, v ∈ B' ↔ g⁻¹ v ∈ B := by
  have hreach : ∀ (g : Perm (Fin Γ.N)), g ∈ G → ∀ u v : Fin Γ.N,
      Γ.toGraph.Reachable (g u) (g v) ↔ Γ.toGraph.Reachable u v := by
    intro g hg u v
    constructor
    · intro h
      have hinj : ∀ a b : Fin Γ.N, Γ.toGraph.Adj a b → Γ.toGraph.Adj (g⁻¹ a) (g⁻¹ b) := by
        intro a b hab
        rw [← hinv g hg (g⁻¹ a) (g⁻¹ b)]
        simpa using hab
      have hwalk : ∀ {a b}, Γ.toGraph.Walk a b → Γ.toGraph.Walk (g⁻¹ a) (g⁻¹ b) := fun w =>
        SimpleGraph.Walk.map ⟨fun x => g⁻¹ x, fun {a b} hab => hinj a b hab⟩ w
      obtain ⟨w⟩ := h
      simpa using (hwalk w).reachable
    · intro h
      obtain ⟨w⟩ := h
      exact (SimpleGraph.Walk.map ⟨fun x => g x, fun {a b} hab => (hinv g hg a b).2 hab⟩ w).reachable
  intro g hg B hB
  obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil B (graphComponents_nonempty Γ B hB)
  obtain ⟨B', hB', hgu⟩ := graphComponents_cover Γ (g u₀)
  refine ⟨B', hB', fun v => ?_⟩
  have heqv1 : v ∈ B' ↔ Γ.toGraph.Reachable (g u₀) v := by
    constructor
    · intro hv; exact (graphComponents_same_iff Γ (g u₀) v).1 ⟨B', hB', hgu, hv⟩
    · intro hr
      obtain ⟨B'', hB'', h1, h2⟩ := (graphComponents_same_iff Γ (g u₀) v).2 hr
      rwa [graphComponents_disjoint Γ B' hB' B'' hB'' (g u₀) hgu h1]
  have heqv2 : g⁻¹ v ∈ B ↔ Γ.toGraph.Reachable u₀ (g⁻¹ v) := by
    constructor
    · intro hv; exact (graphComponents_same_iff Γ u₀ (g⁻¹ v)).1 ⟨B, hB, hu₀, hv⟩
    · intro hr
      obtain ⟨B'', hB'', h1, h2⟩ := (graphComponents_same_iff Γ u₀ (g⁻¹ v)).2 hr
      rwa [graphComponents_disjoint Γ B hB B'' hB'' u₀ hu₀ h1]
  rw [heqv1, heqv2, ← hreach g hg u₀ (g⁻¹ v)]
  simp

/-- Compute connected components of `Γ` in the oracle monad.

Uncharged local steps:
* `O(Γ.N^3)` worst-case (`O(Γ.N^2)` sparse) materialized Floyd-Warshall reachability closure in
  `graphComponents`, charged by `stepsLinP (Γ.N * Γ.N * Γ.N + Γ.N + 1)`. -/
def graphComponentsP (Γ : GraphData) : GProg (List (List (Fin Γ.N))) := do
  stepsLinP (Γ.N * Γ.N * Γ.N + Γ.N + 1)
  pure (graphComponents Γ)

theorem run_graphComponentsP (O : GOracle) (Γ : GraphData) :
    (graphComponentsP Γ).run O = graphComponents Γ := by
  simp [graphComponentsP]

theorem graphComponentsP_cost {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ Γ : GraphData, (graphComponentsP Γ).cost O ≤ K * (Γ.N + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hB : PolyB fun X => (X * X * X + X + 1) * (K₀ * 3 ^ K₀) :=
    polyB_mul
      (polyB_add (polyB_add (polyB_mul (polyB_mul polyB_id polyB_id) polyB_id)
        polyB_id) (polyB_const 1))
      (polyB_const (K₀ * 3 ^ K₀))
  obtain ⟨K, hK⟩ := hB
  refine ⟨K, fun Γ => le_trans ?_ (hK Γ.N)⟩
  simp only [graphComponentsP, Prog.cost_bind, Prog.cost_pure', add_zero]
  exact cost_stepsLinP hK₀ _

/-- Union of a list of graph adjacency matrices on `Fin N`. -/
def unionGraphData (N : ℕ) (adjs : List (Fin N → Fin N → Bool)) : GraphData :=
  ⟨N, fun i j => adjs.any fun adj => adj i j || adj j i⟩

theorem unionGraphData_adj (N : ℕ) (adjs : List (Fin N → Fin N → Bool)) (i j : Fin N) :
    (unionGraphData N adjs).toGraph.Adj i j ↔
      ∃ adj ∈ adjs, (GraphData.mk N adj).toGraph.Adj i j := by
  simp only [unionGraphData, GraphData.toGraph, List.any_eq_true, Bool.or_eq_true]
  constructor
  · rintro ⟨hne, ⟨adj, hadj, h1 | h2⟩ | ⟨adj, hadj, h1 | h2⟩⟩
    · exact ⟨adj, hadj, hne, Or.inl h1⟩
    · exact ⟨adj, hadj, hne, Or.inr h2⟩
    · exact ⟨adj, hadj, hne, Or.inr h1⟩
    · exact ⟨adj, hadj, hne, Or.inl h2⟩
  · rintro ⟨adj, hadj, hne, h1 | h2⟩
    · exact ⟨hne, Or.inl ⟨adj, hadj, Or.inl h1⟩⟩
    · exact ⟨hne, Or.inl ⟨adj, hadj, Or.inr h2⟩⟩

theorem unionGraphData_invariant {N : ℕ} {G : Subgroup (Perm (Fin N))}
    {adjs : List (Fin N → Fin N → Bool)}
    (hinv : ∀ adj ∈ adjs, ∀ g ∈ G, ∀ i j : Fin N,
      (GraphData.mk N adj).toGraph.Adj (g i) (g j) ↔ (GraphData.mk N adj).toGraph.Adj i j) :
    ∀ g ∈ G, ∀ i j : Fin (unionGraphData N adjs).N,
      (unionGraphData N adjs).toGraph.Adj (g i) (g j) ↔
        (unionGraphData N adjs).toGraph.Adj i j := by
  intro g hg i j
  have h1 := unionGraphData_adj N adjs (g i) (g j)
  have h2 := unionGraphData_adj N adjs i j
  exact h1.trans ((exists_congr fun adj => and_congr_right fun hadj => hinv adj hadj g hg i j).trans h2.symm)

/-- Join of partitions / connected components of the union of `adjs`. -/
def joinPartitions (N : ℕ) (adjs : List (Fin N → Fin N → Bool)) : List (List (Fin N)) :=
  graphComponents (unionGraphData N adjs)

theorem joinPartitions_invariant {N : ℕ} {G : Subgroup (Perm (Fin N))}
    {adjs : List (Fin N → Fin N → Bool)}
    (hinv : ∀ adj ∈ adjs, ∀ g ∈ G, ∀ i j : Fin N,
      (GraphData.mk N adj).toGraph.Adj (g i) (g j) ↔ (GraphData.mk N adj).toGraph.Adj i j) :
    ∀ g ∈ G, ∀ B ∈ joinPartitions N adjs, ∃ B' ∈ joinPartitions N adjs,
      ∀ v : Fin N, v ∈ B' ↔ g⁻¹ v ∈ B :=
  graphComponents_invariant (Γ := unionGraphData N adjs) (G := G) (unionGraphData_invariant hinv)

/-- Compute the join of connected components of a list of adjacency matrices on `Fin N`.

Uncharged local steps: `O(|adjs| · N^2 + N^3)` worst-case (`O(|adjs| · N^2)` sparse)
materialized Floyd-Warshall reachability closure in `graphComponents`, charged by `stepsLinP`. -/
def joinPartitionsP (N : ℕ) (adjs : List (Fin N → Fin N → Bool)) : GProg (List (List (Fin N))) := do
  stepsLinP (adjs.length * (N * N + 1) + 1)
  graphComponentsP (unionGraphData N adjs)

theorem run_joinPartitionsP (O : GOracle) (N : ℕ) (adjs : List (Fin N → Fin N → Bool)) :
    (joinPartitionsP N adjs).run O = joinPartitions N adjs := by
  exact (Prog.run_bind O (stepsLinP (adjs.length * (N * N + 1) + 1)) _).trans
    (run_graphComponentsP O (unionGraphData N adjs))

theorem joinPartitionsP_cost {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ N adjs, (joinPartitionsP N adjs).cost O ≤ K * (N + adjs.length + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := graphComponentsP_cost hO
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hB : PolyB fun X => (X * (X * X + 1) + 1) * (K₀ * 3 ^ K₀) + K₁ * (X + 2) ^ K₁ :=
    polyB_add
      (polyB_mul
        (polyB_add (polyB_mul polyB_id (polyB_add (polyB_mul polyB_id polyB_id) (polyB_const 1)))
          (polyB_const 1))
        (polyB_const (K₀ * 3 ^ K₀)))
      (polyB_mul (polyB_const K₁) (polyB_pow (polyB_add polyB_id (polyB_const 2)) K₁))
  obtain ⟨K, hK⟩ := hB
  refine ⟨K, fun N adjs => le_trans ?_ (hK (N + adjs.length))⟩
  refine (Nat.le_of_eq (Prog.cost_bind O (stepsLinP (adjs.length * (N * N + 1) + 1)) _)).trans ?_
  have h1 : (stepsLinP (adjs.length * (N * N + 1) + 1)).cost O ≤
      ((N + adjs.length) * ((N + adjs.length) * (N + adjs.length) + 1) + 1) * (K₀ * 3 ^ K₀) := by
    refine (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ ?_)
    have ha : adjs.length ≤ N + adjs.length := by omega
    have hn : N ≤ N + adjs.length := by omega
    gcongr
  have h2 : (graphComponentsP (unionGraphData N adjs)).cost O ≤
      K₁ * (N + adjs.length + 2) ^ K₁ :=
    (hK₁ (unionGraphData N adjs)).trans (Nat.mul_le_mul_left K₁ (Nat.pow_le_pow_left
      (by change N + 2 ≤ N + adjs.length + 2; omega) K₁))
  exact Nat.add_le_add h1 h2

/-! #### Generalized `t`-tuple orbital graphs (`t ≤ 3`, `2 * t ≤ 6`) -/

/-- Deduplicate a list preserving the order of first appearance. -/
def dedupFirstAux {α : Type*} [DecidableEq α] : List α → List α → List α
  | seen, [] => seen
  | seen, x :: xs =>
      if x ∈ seen then dedupFirstAux seen xs else dedupFirstAux (seen ++ [x]) xs

def dedupFirst {α : Type*} [DecidableEq α] (l : List α) : List α :=
  dedupFirstAux [] l

theorem mem_dedupFirstAux {α : Type*} [DecidableEq α] (seen l : List α) (y : α) :
    y ∈ dedupFirstAux seen l ↔ y ∈ seen ∨ y ∈ l := by
  induction l generalizing seen with
  | nil => simp [dedupFirstAux]
  | cons x xs ih =>
    simp only [dedupFirstAux]
    split_ifs with hx
    · rw [ih]
      constructor
      · rintro (hy | hy)
        · exact Or.inl hy
        · exact Or.inr (List.mem_cons_of_mem _ hy)
      · rintro (hy | hy)
        · exact Or.inl hy
        · rcases List.mem_cons.1 hy with rfl | hy
          · exact Or.inl hx
          · exact Or.inr hy
    · rw [ih]
      simp only [List.mem_append, List.mem_cons]
      tauto

theorem mem_dedupFirst {α : Type*} [DecidableEq α] (l : List α) (y : α) :
    y ∈ dedupFirst l ↔ y ∈ l := by
  simp [dedupFirst, mem_dedupFirstAux]

theorem nodup_dedupFirstAux {α : Type*} [DecidableEq α] (seen l : List α) (hs : seen.Nodup) :
    (dedupFirstAux seen l).Nodup := by
  induction l generalizing seen with
  | nil => exact hs
  | cons x xs ih =>
    simp only [dedupFirstAux]
    split_ifs with hx
    · exact ih seen hs
    · refine ih (seen ++ [x]) ?_
      rw [List.nodup_append]
      exact ⟨hs, List.nodup_singleton x, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb; intro heq; subst heq; exact hx ha⟩

theorem nodup_dedupFirst {α : Type*} [DecidableEq α] (l : List α) :
    (dedupFirst l).Nodup :=
  nodup_dedupFirstAux [] l List.nodup_nil

theorem length_dedupFirstAux_le {α : Type*} [DecidableEq α] (seen l : List α) :
    (dedupFirstAux seen l).length ≤ seen.length + l.length := by
  induction l generalizing seen with
  | nil => simp [dedupFirstAux]
  | cons x xs ih =>
    simp only [dedupFirstAux, List.length_cons]
    split_ifs
    · exact (ih seen).trans (by omega)
    · exact (ih (seen ++ [x])).trans (by simp; omega)

theorem length_dedupFirst_le {α : Type*} [DecidableEq α] (l : List α) :
    (dedupFirst l).length ≤ l.length := by
  simpa [dedupFirst] using length_dedupFirstAux_le [] l

theorem dedupFirstAux_map_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (seen l : List α) :
    dedupFirstAux (seen.map f) (l.map f) = (dedupFirstAux seen l).map f := by
  induction l generalizing seen with
  | nil => simp [dedupFirstAux]
  | cons x xs ih =>
    simp only [List.map_cons, dedupFirstAux]
    have hmem : f x ∈ seen.map f ↔ x ∈ seen :=
      ⟨fun h => by obtain ⟨y, hy, hyx⟩ := List.mem_map.1 h; rwa [← hf hyx],
       fun h => List.mem_map_of_mem h⟩
    by_cases h1 : f x ∈ seen.map f <;> by_cases h2 : x ∈ seen
    · rw [ite_eq_left h1, ite_eq_left h2]; exact ih seen
    · exact absurd (hmem.1 h1) h2
    · exact absurd (hmem.2 h2) h1
    · rw [ite_eq_right h1, ite_eq_right h2, ← List.map_singleton, ← List.map_append]
      exact ih (seen ++ [x])

theorem dedupFirst_map_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (l : List α) :
    dedupFirst (l.map f) = (dedupFirst l).map f := by
  simpa [dedupFirst] using dedupFirstAux_map_inj hf [] l

/-- Index of `x` in `l`, defaulting to `0`. -/
def listIdxOf {α : Type*} [DecidableEq α] (x : α) : List α → ℕ
  | [] => 0
  | y :: ys => if x = y then 0 else listIdxOf x ys + 1

theorem listIdxOf_lt {α : Type*} [DecidableEq α] {x : α} {l : List α} (hx : x ∈ l) :
    listIdxOf x l < l.length := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [listIdxOf, List.length_cons]
    split_ifs with hxy
    · omega
    · rcases List.mem_cons.1 hx with rfl | hx'
      · exact absurd rfl hxy
      · exact Nat.succ_lt_succ (ih hx')

theorem getElem_listIdxOf {α : Type*} [DecidableEq α] {x : α} {l : List α} (hx : x ∈ l) :
    l[listIdxOf x l]'(listIdxOf_lt hx) = x := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [listIdxOf]
    split_ifs with hxy
    · subst hxy; rfl
    · rcases List.mem_cons.1 hx with rfl | hx'
      · exact absurd rfl hxy
      · exact ih hx'

theorem listIdxOf_map_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (x : α) (l : List α) :
    listIdxOf (f x) (l.map f) = listIdxOf x l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, listIdxOf]
    by_cases h1 : f x = f y <;> by_cases h2 : x = y
    · rw [ite_eq_left h1, ite_eq_left h2]
    · exact absurd (hf h1) h2
    · exact absurd (congrArg f h2) h1
    · rw [ite_eq_right h1, ite_eq_right h2, ih]

/-- Canonical compression of a pair of `t`-tuples `(ω₁, ω₂)` into `(k, sig, y : Fin k ↪ Fin n)`
with `k ≤ 2 * t`. -/
def pairRawList {t n : ℕ} (ω₁ ω₂ : Fin t ↪ Fin n) : List (Fin n) :=
  (List.finRange t).map ω₁ ++ (List.finRange t).map ω₂

def pairEmbOfPair {t n : ℕ} (ω₁ ω₂ : Fin t ↪ Fin n) :
    Σ k : ℕ, (Fin (2 * t) → ℕ) × (Fin k ↪ Fin n) :=
  let raw := pairRawList ω₁ ω₂
  let vals := dedupFirst raw
  have hlen : raw.length = 2 * t := by simp [raw, pairRawList]; omega
  let sig : Fin (2 * t) → ℕ := fun j => listIdxOf (raw[j.1]'(by omega)) vals
  let y : Fin vals.length ↪ Fin n :=
    ⟨fun i => vals[i.1]'i.2, fun i₁ i₂ h => Fin.ext ((List.Nodup.getElem_inj_iff (nodup_dedupFirst raw)).1 h)⟩
  ⟨vals.length, sig, y⟩

theorem pairEmbOfPair_fst_le {t n : ℕ} (ω₁ ω₂ : Fin t ↪ Fin n) :
    (pairEmbOfPair ω₁ ω₂).1 ≤ 2 * t := by
  dsimp only [pairEmbOfPair]
  refine (length_dedupFirst_le _).trans ?_
  simp [pairRawList]; omega

theorem pairEmbOfPair_reconstruct {t n : ℕ} (ω₁ ω₂ : Fin t ↪ Fin n) (j : Fin (2 * t)) :
    let ⟨k, sig, y⟩ := pairEmbOfPair ω₁ ω₂
    ∃ hj : sig j < k, y ⟨sig j, hj⟩ = (pairRawList ω₁ ω₂)[j.1]'(by simp [pairRawList]; omega) := by
  dsimp only [pairEmbOfPair]
  have hjmem : (pairRawList ω₁ ω₂)[j.1]'(by simp [pairRawList]; omega) ∈ dedupFirst (pairRawList ω₁ ω₂) :=
    (mem_dedupFirst _ _).2 (List.getElem_mem _)
  refine ⟨listIdxOf_lt hjmem, ?_⟩
  exact getElem_listIdxOf hjmem

theorem pairEmbOfPair_map {t n : ℕ} (ω₁ ω₂ : Fin t ↪ Fin n) (π : Perm (Fin n)) :
    let p := pairEmbOfPair ω₁ ω₂
    let p' := pairEmbOfPair (ω₁.trans π.toEmbedding) (ω₂.trans π.toEmbedding)
    ∃ hlen : p'.1 = p.1,
      p'.2.1 = p.2.1 ∧
      ∀ i : Fin p.1, p'.2.2 ⟨i.1, by omega⟩ = π (p.2.2 i) := by
  have hraw : pairRawList (ω₁.trans π.toEmbedding) (ω₂.trans π.toEmbedding) =
      (pairRawList ω₁ ω₂).map π := by
    simp [pairRawList, List.map_append, List.map_map]
  have hvals : dedupFirst (pairRawList (ω₁.trans π.toEmbedding) (ω₂.trans π.toEmbedding)) =
      (dedupFirst (pairRawList ω₁ ω₂)).map π := by
    rw [hraw]
    exact dedupFirst_map_inj π.injective _
  have hlen : (pairEmbOfPair (ω₁.trans π.toEmbedding) (ω₂.trans π.toEmbedding)).1 =
      (pairEmbOfPair ω₁ ω₂).1 := by
    change (dedupFirst _).length = (dedupFirst _).length
    rw [hvals, List.length_map]
  refine ⟨hlen, funext fun j => ?_, fun i => ?_⟩
  · change listIdxOf ((pairRawList (ω₁.trans π.toEmbedding) (ω₂.trans π.toEmbedding))[j.1]'_)
        (dedupFirst (pairRawList (ω₁.trans π.toEmbedding) (ω₂.trans π.toEmbedding))) =
      listIdxOf ((pairRawList ω₁ ω₂)[j.1]'_) (dedupFirst (pairRawList ω₁ ω₂))
    rw [hvals]
    have hget : (pairRawList (ω₁.trans π.toEmbedding) (ω₂.trans π.toEmbedding))[j.1]'(by
        simp [pairRawList]; omega) =
        π ((pairRawList ω₁ ω₂)[j.1]'(by simp [pairRawList]; omega)) := by
      simp only [hraw, List.getElem_map]
    rw [hget]
    exact listIdxOf_map_inj π.injective _ _
  · change (dedupFirst (pairRawList (ω₁.trans π.toEmbedding) (ω₂.trans π.toEmbedding)))[i.1]'_ =
        π ((dedupFirst (pairRawList ω₁ ω₂))[i.1]'i.2)
    simp only [hvals, List.getElem_map]
    rfl

/-- Boolean check whether two pairs `(ω₁, ω₂)` and `(ω'₁, ω'₂)` of `t`-tuples lie in the same
orbit under `orbs k` (`k ≤ 2 * t`). -/
def samePairOrbBool {t n : ℕ} (orbs : (k : ℕ) → List (List (Fin k ↪ Fin n)))
    (ω₁ ω₂ ω'₁ ω'₂ : Fin t ↪ Fin n) : Bool :=
  let p₁ := pairEmbOfPair ω₁ ω₂
  let p₂ := pairEmbOfPair ω'₁ ω'₂
  if h : p₁.1 = p₂.1 then
    decide (p₁.2.1 = p₂.2.1) &&
      (orbs p₁.1).any fun B =>
        decide (p₁.2.2 ∈ B) &&
          decide ((⟨fun i => p₂.2.2 ⟨i.1, h ▸ i.2⟩,
            fun _ _ hij => Fin.ext (@congrArg (Fin p₂.1) ℕ _ _ Fin.val
              (p₂.2.2.injective hij))⟩ : Fin p₁.1 ↪ Fin n) ∈ B)
  else false

theorem samePairOrbBool_iff {t n : ℕ} {G : Subgroup (Perm (Fin n))}
    {orbs : (k : ℕ) → List (List (Fin k ↪ Fin n))}
    (horbs : ∀ k ≤ 2 * t, ∀ x y : Fin k ↪ Fin n,
      (∃ B ∈ orbs k, x ∈ B ∧ y ∈ B) ↔ ∃ π ∈ G, x.trans π.toEmbedding = y)
    (ω₁ ω₂ ω'₁ ω'₂ : Fin t ↪ Fin n) :
    samePairOrbBool orbs ω₁ ω₂ ω'₁ ω'₂ = true ↔
      ∃ π ∈ G, ω₁.trans π.toEmbedding = ω'₁ ∧ ω₂.trans π.toEmbedding = ω'₂ := by
  unfold samePairOrbBool
  dsimp only
  set p₁ := pairEmbOfPair ω₁ ω₂
  set p₂ := pairEmbOfPair ω'₁ ω'₂
  constructor
  · intro h
    split_ifs at h with hlen
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨hsig, B, hB, hy₁, hy₂⟩ := h
    let y₂' : Fin p₁.1 ↪ Fin n := ⟨fun i => p₂.2.2 ⟨i.1, hlen ▸ i.2⟩,
      fun _ _ hij => Fin.ext (@congrArg (Fin p₂.1) ℕ _ _ Fin.val (p₂.2.2.injective hij))⟩
    obtain ⟨π, hπ, hxy⟩ := (horbs p₁.1 (pairEmbOfPair_fst_le ω₁ ω₂) p₁.2.2 y₂').1 ⟨B, hB, hy₁, hy₂⟩
    refine ⟨π, hπ, ?_, ?_⟩
    · ext a
      have hr₁ := pairEmbOfPair_reconstruct ω₁ ω₂ ⟨a.1, by omega⟩
      have hr₂ := pairEmbOfPair_reconstruct ω'₁ ω'₂ ⟨a.1, by omega⟩
      dsimp only [p₁, p₂] at hr₁ hr₂ hlen hsig hxy
      obtain ⟨hj₁, hval₁⟩ := hr₁
      obtain ⟨hj₂, hval₂⟩ := hr₂
      have hraw₁ : (pairRawList ω₁ ω₂)[a.1]'(by simp [pairRawList]; omega) = ω₁ a := by
        simp [pairRawList, List.getElem_append_left]
      have hraw₂ : (pairRawList ω'₁ ω'₂)[a.1]'(by simp [pairRawList]; omega) = ω'₁ a := by
        simp [pairRawList, List.getElem_append_left]
      rw [hraw₁] at hval₁
      rw [hraw₂] at hval₂
      have hsig_a := congrFun hsig ⟨a.1, by omega⟩
      have hj₂' : p₁.2.1 ⟨a.1, by omega⟩ < p₁.1 := by
        change (pairEmbOfPair ω₁ ω₂).2.1 ⟨a.1, by omega⟩ < p₁.1
        rw [hsig_a, hlen]; exact hj₂
      have hj₂'' : p₁.2.1 ⟨a.1, by omega⟩ < p₂.1 := hlen ▸ hj₂'
      have hπa := congrArg (fun e : Fin p₁.1 ↪ Fin n => e ⟨p₁.2.1 ⟨a.1, by omega⟩, hj₂'⟩) hxy
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at hπa
      change π (p₁.2.2 ⟨p₁.2.1 ⟨a.1, by omega⟩, hj₁⟩) = p₂.2.2 ⟨p₁.2.1 ⟨a.1, by omega⟩, hj₂''⟩ at hπa
      rw [hval₁] at hπa
      have hidx : (⟨p₁.2.1 ⟨a.1, by omega⟩, hj₂''⟩ : Fin p₂.1) =
          ⟨p₂.2.1 ⟨a.1, by omega⟩, hj₂⟩ := Fin.ext hsig_a
      rw [hidx, hval₂] at hπa
      exact congrArg Fin.val hπa
    · ext a
      have hr₁ := pairEmbOfPair_reconstruct ω₁ ω₂ ⟨t + a.1, by omega⟩
      have hr₂ := pairEmbOfPair_reconstruct ω'₁ ω'₂ ⟨t + a.1, by omega⟩
      dsimp only [p₁, p₂] at hr₁ hr₂ hlen hsig hxy
      obtain ⟨hj₁, hval₁⟩ := hr₁
      obtain ⟨hj₂, hval₂⟩ := hr₂
      have hraw₁ : (pairRawList ω₁ ω₂)[t + a.1]'(by simp [pairRawList]) = ω₂ a := by
        simp [pairRawList, List.getElem_append_right]
      have hraw₂ : (pairRawList ω'₁ ω'₂)[t + a.1]'(by simp [pairRawList]) = ω'₂ a := by
        simp [pairRawList, List.getElem_append_right]
      rw [hraw₁] at hval₁
      rw [hraw₂] at hval₂
      have hsig_a := congrFun hsig ⟨t + a.1, by omega⟩
      have hj₂' : p₁.2.1 ⟨t + a.1, by omega⟩ < p₁.1 := by
        change (pairEmbOfPair ω₁ ω₂).2.1 ⟨t + a.1, by omega⟩ < p₁.1
        rw [hsig_a, hlen]; exact hj₂
      have hj₂'' : p₁.2.1 ⟨t + a.1, by omega⟩ < p₂.1 := hlen ▸ hj₂'
      have hπa := congrArg (fun e : Fin p₁.1 ↪ Fin n => e ⟨p₁.2.1 ⟨t + a.1, by omega⟩, hj₂'⟩) hxy
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at hπa
      change π (p₁.2.2 ⟨p₁.2.1 ⟨t + a.1, by omega⟩, hj₁⟩) =
        p₂.2.2 ⟨p₁.2.1 ⟨t + a.1, by omega⟩, hj₂''⟩ at hπa
      rw [hval₁] at hπa
      have hidx : (⟨p₁.2.1 ⟨t + a.1, by omega⟩, hj₂''⟩ : Fin p₂.1) =
          ⟨p₂.2.1 ⟨t + a.1, by omega⟩, hj₂⟩ := Fin.ext hsig_a
      rw [hidx, hval₂] at hπa
      exact congrArg Fin.val hπa
  · rintro ⟨π, hπ, h1, h2⟩
    subst h1; subst h2
    obtain ⟨hlen, hsig, hy⟩ := pairEmbOfPair_map ω₁ ω₂ π
    rw [dite_eq_left (by exact hlen.symm)]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
    refine ⟨hsig.symm, ?_⟩
    let y₂' : Fin p₁.1 ↪ Fin n := ⟨fun i => p₂.2.2 ⟨i.1, hlen.symm ▸ i.2⟩,
      fun _ _ hij => Fin.ext (@congrArg (Fin p₂.1) ℕ _ _ Fin.val (p₂.2.2.injective hij))⟩
    have htrans : p₁.2.2.trans π.toEmbedding = y₂' := by
      ext i
      change (π (p₁.2.2 i) : ℕ) = (p₂.2.2 ⟨i.1, _⟩ : ℕ)
      exact congrArg Fin.val (hy i).symm
    obtain ⟨B, hB, hb₁, hb₂⟩ := (horbs p₁.1 (pairEmbOfPair_fst_le ω₁ ω₂) p₁.2.2 y₂').2 ⟨π, hπ, htrans⟩
    exact ⟨B, hB, hb₁, hb₂⟩

/-- Symmetrized orbital graph on `Fin O_orb.length` determined by a pair `(x₁, x₂)` of `t`-tuples. -/
def tupleOrbitalGraph {t n : ℕ} (O_orb : List (Fin t ↪ Fin n))
    (orbs : (k : ℕ) → List (List (Fin k ↪ Fin n))) (x₁ x₂ : Fin t ↪ Fin n) : GraphData :=
  symGraphData ⟨O_orb.length, fun u v =>
    samePairOrbBool orbs x₁ x₂ (O_orb.get u) (O_orb.get v)⟩

/-- Computable induced permutation of `π : Perm (Fin n)` on `Fin O_orb.length` when `O_orb` is
`Nodup` and closed under `π` and `π⁻¹`. -/
def permOnTupleList {t n : ℕ} (O_orb : List (Fin t ↪ Fin n)) (hnd : O_orb.Nodup)
    (π : Perm (Fin n))
    (hclosed : ∀ u : Fin O_orb.length, (O_orb.get u).trans π.toEmbedding ∈ O_orb)
    (hclosedInv : ∀ u : Fin O_orb.length, (O_orb.get u).trans π⁻¹.toEmbedding ∈ O_orb) :
    Perm (Fin O_orb.length) :=
  let toIdx : Fin O_orb.length → Fin O_orb.length := fun u =>
    ⟨O_orb.idxOf ((O_orb.get u).trans π.toEmbedding), List.idxOf_lt_length_of_mem (hclosed u)⟩
  let invIdx : Fin O_orb.length → Fin O_orb.length := fun u =>
    ⟨O_orb.idxOf ((O_orb.get u).trans π⁻¹.toEmbedding), List.idxOf_lt_length_of_mem (hclosedInv u)⟩
  { toFun := toIdx
    invFun := invIdx
    left_inv := fun u => by
      have h1 : O_orb.get (toIdx u) = (O_orb.get u).trans π.toEmbedding := by
        change O_orb[O_orb.idxOf ((O_orb.get u).trans π.toEmbedding)]'(List.idxOf_lt_length_of_mem (hclosed u)) = _
        exact List.getElem_idxOf _
      have h2 : O_orb.get (invIdx (toIdx u)) = (O_orb.get (toIdx u)).trans π⁻¹.toEmbedding := by
        change O_orb[O_orb.idxOf ((O_orb.get (toIdx u)).trans π⁻¹.toEmbedding)]'(List.idxOf_lt_length_of_mem (hclosedInv _)) = _
        exact List.getElem_idxOf _
      rw [h1] at h2
      have h3 : ((O_orb.get u).trans π.toEmbedding).trans π⁻¹.toEmbedding = O_orb.get u := by
        ext a; exact congrArg Fin.val (π.symm_apply_apply _)
      rw [h3] at h2
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 h2)
    right_inv := fun u => by
      have h1 : O_orb.get (invIdx u) = (O_orb.get u).trans π⁻¹.toEmbedding := by
        change O_orb[O_orb.idxOf ((O_orb.get u).trans π⁻¹.toEmbedding)]'(List.idxOf_lt_length_of_mem (hclosedInv u)) = _
        exact List.getElem_idxOf _
      have h2 : O_orb.get (toIdx (invIdx u)) = (O_orb.get (invIdx u)).trans π.toEmbedding := by
        change O_orb[O_orb.idxOf ((O_orb.get (invIdx u)).trans π.toEmbedding)]'(List.idxOf_lt_length_of_mem (hclosed _)) = _
        exact List.getElem_idxOf _
      rw [h1] at h2
      have h3 : ((O_orb.get u).trans π⁻¹.toEmbedding).trans π.toEmbedding = O_orb.get u := by
        ext a; exact congrArg Fin.val (π.apply_symm_apply _)
      rw [h3] at h2
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 h2) }

theorem permOnTupleList_apply {t n : ℕ} (O_orb : List (Fin t ↪ Fin n)) (hnd : O_orb.Nodup)
    (π : Perm (Fin n))
    (hclosed : ∀ u : Fin O_orb.length, (O_orb.get u).trans π.toEmbedding ∈ O_orb)
    (hclosedInv : ∀ u : Fin O_orb.length, (O_orb.get u).trans π⁻¹.toEmbedding ∈ O_orb)
    (u : Fin O_orb.length) :
    O_orb.get (permOnTupleList O_orb hnd π hclosed hclosedInv u) =
      (O_orb.get u).trans π.toEmbedding := by
  change O_orb[O_orb.idxOf ((O_orb.get u).trans π.toEmbedding)]'(List.idxOf_lt_length_of_mem (hclosed u)) = _
  exact List.getElem_idxOf _

theorem tupleOrbitalGraph_invariant {t n : ℕ} {G : Subgroup (Perm (Fin n))}
    (O_orb : List (Fin t ↪ Fin n)) (hnd : O_orb.Nodup)
    (orbs : (k : ℕ) → List (List (Fin k ↪ Fin n)))
    (horbs : ∀ k ≤ 2 * t, ∀ x y : Fin k ↪ Fin n,
      (∃ B ∈ orbs k, x ∈ B ∧ y ∈ B) ↔ ∃ π ∈ G, x.trans π.toEmbedding = y)
    (x₁ x₂ : Fin t ↪ Fin n)
    (π : Perm (Fin n)) (hπ : π ∈ G)
    (hclosed : ∀ u : Fin O_orb.length, (O_orb.get u).trans π.toEmbedding ∈ O_orb)
    (hclosedInv : ∀ u : Fin O_orb.length, (O_orb.get u).trans π⁻¹.toEmbedding ∈ O_orb)
    (u v : Fin O_orb.length) :
    let σ := permOnTupleList O_orb hnd π hclosed hclosedInv
    (tupleOrbitalGraph O_orb orbs x₁ x₂).toGraph.Adj (σ u) (σ v) ↔
      (tupleOrbitalGraph O_orb orbs x₁ x₂).toGraph.Adj u v := by
  intro σ
  change (symGraphData ⟨O_orb.length, fun u v =>
    samePairOrbBool orbs x₁ x₂ (O_orb.get u) (O_orb.get v)⟩).toGraph.Adj (σ u) (σ v) ↔
    (symGraphData ⟨O_orb.length, fun u v =>
      samePairOrbBool orbs x₁ x₂ (O_orb.get u) (O_orb.get v)⟩).toGraph.Adj u v
  rw [symGraphData_toGraph_adj ⟨O_orb.length, _⟩ (σ u) (σ v),
    symGraphData_toGraph_adj ⟨O_orb.length, _⟩ u v]
  simp only [GraphData.toGraph]
  have heq : ∀ a b : Fin O_orb.length,
      samePairOrbBool orbs x₁ x₂ (O_orb.get (σ a)) (O_orb.get (σ b)) = true ↔
        samePairOrbBool orbs x₁ x₂ (O_orb.get a) (O_orb.get b) = true := by
    intro a b
    rw [permOnTupleList_apply, permOnTupleList_apply, samePairOrbBool_iff horbs,
      samePairOrbBool_iff horbs]
    constructor
    · rintro ⟨τ, hτ, h1, h2⟩
      refine ⟨π⁻¹ * τ, G.mul_mem (G.inv_mem hπ) hτ, ?_, ?_⟩
      · ext i
        have hi := congrArg (fun e : Fin t ↪ Fin n => e i) h1
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at hi ⊢
        change ((π⁻¹ : Perm (Fin n)) (τ (x₁ i)) : ℕ) = (O_orb.get a i : ℕ)
        rw [hi]; simp
      · ext i
        have hi := congrArg (fun e : Fin t ↪ Fin n => e i) h2
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at hi ⊢
        change ((π⁻¹ : Perm (Fin n)) (τ (x₂ i)) : ℕ) = (O_orb.get b i : ℕ)
        rw [hi]; simp
    · rintro ⟨τ, hτ, h1, h2⟩
      refine ⟨π * τ, G.mul_mem hπ hτ, ?_, ?_⟩
      · ext i
        have hi := congrArg (fun e : Fin t ↪ Fin n => e i) h1
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at hi ⊢
        change (π (τ (x₁ i)) : ℕ) = (π (O_orb.get a i) : ℕ)
        rw [hi]
      · ext i
        have hi := congrArg (fun e : Fin t ↪ Fin n => e i) h2
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at hi ⊢
        change (π (τ (x₂ i)) : ℕ) = (π (O_orb.get b i) : ℕ)
        rw [hi]
  refine and_congr
    ⟨fun h h' => h (congrArg σ h'), fun h h' => h (σ.injective h')⟩
    (or_congr (heq u v) (heq v u))

theorem tupleOrbitalGraph_adj_iff {t n : ℕ} {G : Subgroup (Perm (Fin n))}
    (O_orb : List (Fin t ↪ Fin n))
    (orbs : (k : ℕ) → List (List (Fin k ↪ Fin n)))
    (horbs : ∀ k ≤ 2 * t, ∀ x y : Fin k ↪ Fin n,
      (∃ B ∈ orbs k, x ∈ B ∧ y ∈ B) ↔ ∃ π ∈ G, x.trans π.toEmbedding = y)
    (x₁ x₂ : Fin t ↪ Fin n) (u v : Fin O_orb.length) :
    (tupleOrbitalGraph O_orb orbs x₁ x₂).toGraph.Adj u v ↔
      u ≠ v ∧ ((∃ π ∈ G, x₁.trans π.toEmbedding = O_orb.get u ∧ x₂.trans π.toEmbedding = O_orb.get v) ∨
        (∃ π ∈ G, x₁.trans π.toEmbedding = O_orb.get v ∧ x₂.trans π.toEmbedding = O_orb.get u)) := by
  unfold tupleOrbitalGraph
  rw [symGraphData_toGraph_adj ⟨O_orb.length, _⟩ u v]
  simp only [GraphData.toGraph]
  rw [samePairOrbBool_iff horbs, samePairOrbBool_iff horbs]

/-- Guarded `tupleOrbFastP f a k` that avoids invoking `tupleOrbFastP` when `k > 2 * t`.

Uncharged local steps: those of `tupleOrbFastP` when `k ≤ 2 * t`. -/
def guardedTupleOrbP (f : ℤ[X]) (a : List (ℚ × ℚ)) (t k : ℕ) :
    GProg (List (List (Fin k ↪ Fin f.natDegree))) :=
  if k ≤ 2 * t then tupleOrbFastP f a k else pure []

/-- Build all symmetrized generalized `t`-tuple orbital graphs (`t ≤ 3`, so `2 * t ≤ 6`) on
`O_orb : List (Fin t ↪ Fin f.natDegree)` using `tupleOrbFastP f a k` for `k ≤ 2 * t`.

Uncharged local steps:
* compressing pairs via `pairEmbOfPair` and scanning `orbs k` for each `(u, v)` (`O(|O_orb|^4 · |orbs|)`
  steps, charged by `stepsLinP`). -/
def tupleOrbitalGraphsP (f : ℤ[X]) (a : List (ℚ × ℚ)) (t : ℕ) (_ht : t ≤ 3)
    (O_orb : List (Fin t ↪ Fin f.natDegree)) : GProg (List GraphData) := do
  let o0 ← tupleOrbFastP f a 0
  let o1 ← guardedTupleOrbP f a t 1
  let o2 ← guardedTupleOrbP f a t 2
  let o3 ← guardedTupleOrbP f a t 3
  let o4 ← guardedTupleOrbP f a t 4
  let o5 ← guardedTupleOrbP f a t 5
  let o6 ← guardedTupleOrbP f a t 6
  let orbs : (k : ℕ) → List (List (Fin k ↪ Fin f.natDegree)) := fun k =>
    match k with
    | 0 => o0 | 1 => o1 | 2 => o2 | 3 => o3 | 4 => o4 | 5 => o5 | 6 => o6 | _ => []
  let sz := (o0.map List.length).sum + (o1.map List.length).sum + (o2.map List.length).sum +
    (o3.map List.length).sum + (o4.map List.length).sum + (o5.map List.length).sum +
    (o6.map List.length).sum
  stepsLinP ((O_orb.length * O_orb.length * O_orb.length * O_orb.length + 1) * (sz + 1))
  let pairs := O_orb.flatMap fun x₁ => O_orb.map fun x₂ => (x₁, x₂)
  pure (pairs.map fun p => tupleOrbitalGraph O_orb orbs p.1 p.2)

theorem tupleOrbitalGraphsP_invariant {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (t : ℕ) (ht : t ≤ 3) (O_orb : List (Fin t ↪ Fin f.natDegree)) (hnd : O_orb.Nodup) :
    let out := (tupleOrbitalGraphsP f a t ht O_orb).run O
    (∀ Γ ∈ out,
      ∃ hN : Γ.N = O_orb.length,
      (∀ u v : Fin Γ.N, Γ.adj u v = Γ.adj v u) ∧
      (∀ u : Fin Γ.N, Γ.adj u u = false) ∧
      (∀ π ∈ GalLab f ℓ,
        (hclosed : ∀ u : Fin O_orb.length, (O_orb.get u).trans π.toEmbedding ∈ O_orb) →
        (hclosedInv : ∀ u : Fin O_orb.length, (O_orb.get u).trans π⁻¹.toEmbedding ∈ O_orb) →
        let σ := permOnTupleList O_orb hnd π hclosed hclosedInv
        ∀ u v : Fin O_orb.length,
          Γ.toGraph.Adj (finCongr hN.symm (σ u)) (finCongr hN.symm (σ v)) ↔
            Γ.toGraph.Adj (finCongr hN.symm u) (finCongr hN.symm v)) ∧
      (∃ x₁ ∈ O_orb, ∃ x₂ ∈ O_orb, ∀ u v : Fin O_orb.length,
        Γ.toGraph.Adj (finCongr hN.symm u) (finCongr hN.symm v) ↔
          u ≠ v ∧ ((∃ π ∈ GalLab f ℓ,
            x₁.trans π.toEmbedding = O_orb.get u ∧ x₂.trans π.toEmbedding = O_orb.get v) ∨
            (∃ π ∈ GalLab f ℓ,
              x₁.trans π.toEmbedding = O_orb.get v ∧ x₂.trans π.toEmbedding = O_orb.get u)))) ∧
    (∀ x₁ ∈ O_orb, ∀ x₂ ∈ O_orb, ∃ Γ ∈ out,
      ∃ hN : Γ.N = O_orb.length,
      (∀ u v : Fin Γ.N, Γ.adj u v = Γ.adj v u) ∧
      (∀ u : Fin Γ.N, Γ.adj u u = false) ∧
      ∀ u v : Fin O_orb.length,
        Γ.toGraph.Adj (finCongr hN.symm u) (finCongr hN.symm v) ↔
          u ≠ v ∧ ((∃ π ∈ GalLab f ℓ,
            x₁.trans π.toEmbedding = O_orb.get u ∧ x₂.trans π.toEmbedding = O_orb.get v) ∨
            (∃ π ∈ GalLab f ℓ,
              x₁.trans π.toEmbedding = O_orb.get v ∧ x₂.trans π.toEmbedding = O_orb.get u))) := by
  let orbs : (k : ℕ) → List (List (Fin k ↪ Fin f.natDegree)) := fun k =>
    match k with
    | 0 => (tupleOrbFastP f a 0).run O
    | 1 => (guardedTupleOrbP f a t 1).run O
    | 2 => (guardedTupleOrbP f a t 2).run O
    | 3 => (guardedTupleOrbP f a t 3).run O
    | 4 => (guardedTupleOrbP f a t 4).run O
    | 5 => (guardedTupleOrbP f a t 5).run O
    | 6 => (guardedTupleOrbP f a t 6).run O
    | _ => []
  have hguarded : ∀ k, k ≤ 2 * t → (guardedTupleOrbP f a t k).run O = (tupleOrbFastP f a k).run O :=
    fun k hk => by simp [guardedTupleOrbP, hk]
  have horbs : ∀ k ≤ 2 * t, ∀ x y : Fin k ↪ Fin f.natDegree,
      (∃ B ∈ orbs k, x ∈ B ∧ y ∈ B) ↔ ∃ π ∈ GalLab f ℓ, x.trans π.toEmbedding = y := by
    intro k hk x y
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (tupleOrbFastP_spec hO hg 0).2 x y
    · simp only [orbs, hguarded 1 hk]; exact (tupleOrbFastP_spec hO hg 1).2 x y
    · simp only [orbs, hguarded 2 hk]; exact (tupleOrbFastP_spec hO hg 2).2 x y
    · simp only [orbs, hguarded 3 hk]; exact (tupleOrbFastP_spec hO hg 3).2 x y
    · simp only [orbs, hguarded 4 hk]; exact (tupleOrbFastP_spec hO hg 4).2 x y
    · simp only [orbs, hguarded 5 hk]; exact (tupleOrbFastP_spec hO hg 5).2 x y
    · simp only [orbs, hguarded 6 hk]; exact (tupleOrbFastP_spec hO hg 6).2 x y
  constructor
  · intro Γ hΓ
    simp only [tupleOrbitalGraphsP, Prog.run_bind, Prog.run_pure', List.mem_map] at hΓ
    rcases hΓ with ⟨⟨x₁, x₂⟩, hmem, rfl⟩
    simp only [List.mem_flatMap, List.mem_map] at hmem
    rcases hmem with ⟨x₁', hx₁', x₂', hx₂', heq⟩
    cases heq
    refine ⟨rfl, symGraphData_adj_symm _, symGraphData_adj_irrefl _,
      fun π hπ hclosed hclosedInv u v =>
        tupleOrbitalGraph_invariant O_orb hnd orbs horbs x₁ x₂ π hπ hclosed hclosedInv u v,
      x₁, hx₁', x₂, hx₂', fun u v => tupleOrbitalGraph_adj_iff O_orb orbs horbs x₁ x₂ u v⟩
  · intro x₁ hx₁ x₂ hx₂
    refine ⟨tupleOrbitalGraph O_orb orbs x₁ x₂, ?_, rfl, symGraphData_adj_symm _,
      symGraphData_adj_irrefl _, fun u v => tupleOrbitalGraph_adj_iff O_orb orbs horbs x₁ x₂ u v⟩
    simp only [tupleOrbitalGraphsP, Prog.run_bind, Prog.run_pure', List.mem_map,
      List.mem_flatMap]
    exact ⟨(x₁, x₂), ⟨x₁, hx₁, x₂, hx₂, rfl⟩, rfl⟩

theorem tupleOrbitalGraphsP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    (t : ℕ) (ht : t ≤ 3) :
    ∃ K : ℕ, ∀ f a (O_orb : List (Fin t ↪ Fin f.natDegree)),
      (tupleOrbitalGraphsP f a t ht O_orb).cost O ≤
        K * (f.natDegree ^ 6 + O_orb.length + inSize f a + 2) ^ K := by
  obtain ⟨c0, hc0⟩ := tupleOrbFastP_cost hO hA 0
  obtain ⟨c1, hc1⟩ := tupleOrbFastP_cost hO hA 1
  obtain ⟨c2, hc2⟩ := tupleOrbFastP_cost hO hA 2
  obtain ⟨c3, hc3⟩ := tupleOrbFastP_cost hO hA 3
  obtain ⟨c4, hc4⟩ := tupleOrbFastP_cost hO hA 4
  obtain ⟨c5, hc5⟩ := tupleOrbFastP_cost hO hA 5
  obtain ⟨c6, hc6⟩ := tupleOrbFastP_cost hO hA 6
  obtain ⟨s0, hs0⟩ := tupleOrbFastP_size hO hA 0
  obtain ⟨s1, hs1⟩ := tupleOrbFastP_size hO hA 1
  obtain ⟨s2, hs2⟩ := tupleOrbFastP_size hO hA 2
  obtain ⟨s3, hs3⟩ := tupleOrbFastP_size hO hA 3
  obtain ⟨s4, hs4⟩ := tupleOrbFastP_size hO hA 4
  obtain ⟨s5, hs5⟩ := tupleOrbFastP_size hO hA 5
  obtain ⟨s6, hs6⟩ := tupleOrbFastP_size hO hA 6
  obtain ⟨K₀, hK₀⟩ := hO.cost
  let C : ℕ → ℕ := fun X =>
    c0 * (X + 3) ^ c0 + c1 * (X + 3) ^ c1 + c2 * (X + 3) ^ c2 + c3 * (X + 3) ^ c3 +
      c4 * (X + 3) ^ c4 + c5 * (X + 3) ^ c5 + c6 * (X + 3) ^ c6 +
      (X * X * X * X + 1) * (s0 * (X + 3) ^ s0 + s1 * (X + 3) ^ s1 + s2 * (X + 3) ^ s2 +
        s3 * (X + 3) ^ s3 + s4 * (X + 3) ^ s4 + s5 * (X + 3) ^ s5 + s6 * (X + 3) ^ s6 + 1) *
        (K₀ * 3 ^ K₀)
  have hC : PolyB C := by
    have p3 : PolyB fun X => X + 3 := polyB_add polyB_id (polyB_const 3)
    have hp : ∀ c, PolyB fun X => c * (X + 3) ^ c := fun c => polyB_mul (polyB_const c) (polyB_pow p3 c)
    have psumC := polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (hp c0) (hp c1))
      (hp c2)) (hp c3)) (hp c4)) (hp c5)) (hp c6)
    have psumS := polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add
      (hp s0) (hp s1)) (hp s2)) (hp s3)) (hp s4)) (hp s5)) (hp s6)) (polyB_const 1)
    have px4 := polyB_add (polyB_mul (polyB_mul (polyB_mul polyB_id polyB_id) polyB_id) polyB_id)
      (polyB_const 1)
    exact polyB_add psumC (polyB_mul (polyB_mul px4 psumS) (polyB_const (K₀ * 3 ^ K₀)))
  obtain ⟨K, hK⟩ := hC
  refine ⟨K, fun f a O_orb => le_trans ?_ (hK (f.natDegree ^ 6 + O_orb.length + inSize f a))⟩
  set X := f.natDegree ^ 6 + O_orb.length + inSize f a
  have hpow : ∀ k ≤ 6, f.natDegree ^ k + inSize f a + 2 ≤ X + 3 := by
    intro k hk
    by_cases h0 : f.natDegree = 0
    · rw [h0]; cases k <;> simp [X] <;> omega
    · have := Nat.pow_le_pow_right (Nat.pos_of_ne_zero h0) hk
      omega
  simp only [tupleOrbitalGraphsP, Prog.cost_bind]
  have bc : ∀ {k : ℕ} (c : ℕ), (∀ f a, (tupleOrbFastP f a k).cost O ≤ c * (f.natDegree ^ k + inSize f a + 2) ^ c) →
      k ≤ 6 → (tupleOrbFastP f a k).cost O ≤ c * (X + 3) ^ c := fun c hc hk =>
    (hc f a).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (hpow _ hk) c))
  have bc_g : ∀ {k : ℕ} (c : ℕ),
      (∀ f a, (tupleOrbFastP f a k).cost O ≤ c * (f.natDegree ^ k + inSize f a + 2) ^ c) →
      k ≤ 6 → (guardedTupleOrbP f a t k).cost O ≤ c * (X + 3) ^ c := by
    intro k c hc hk
    unfold guardedTupleOrbP
    split_ifs
    · exact bc c hc hk
    · simp
  have bs_g : ∀ {k : ℕ} (s : ℕ),
      (∀ f a, (((tupleOrbFastP f a k).run O).map List.length).sum ≤ s * (f.natDegree ^ k + inSize f a + 2) ^ s) →
      k ≤ 6 → (((guardedTupleOrbP f a t k).run O).map List.length).sum ≤ s * (X + 3) ^ s := by
    intro k s hs hk
    unfold guardedTupleOrbP
    split_ifs
    · exact (hs f a).trans (Nat.mul_le_mul_left s (Nat.pow_le_pow_left (hpow _ hk) s))
    · simp
  have hc0' := bc c0 hc0 (by decide)
  have hc1' := bc_g c1 hc1 (by decide)
  have hc2' := bc_g c2 hc2 (by decide)
  have hc3' := bc_g c3 hc3 (by decide)
  have hc4' := bc_g c4 hc4 (by decide)
  have hc5' := bc_g c5 hc5 (by decide)
  have hc6' := bc_g c6 hc6 (by decide)
  have hs0' := (hs0 f a).trans (Nat.mul_le_mul_left s0 (Nat.pow_le_pow_left (hpow 0 (by decide)) s0))
  have hs1' := bs_g s1 hs1 (by decide)
  have hs2' := bs_g s2 hs2 (by decide)
  have hs3' := bs_g s3 hs3 (by decide)
  have hs4' := bs_g s4 hs4 (by decide)
  have hs5' := bs_g s5 hs5 (by decide)
  have hs6' := bs_g s6 hs6 (by decide)
  have hO4 : O_orb.length * O_orb.length * O_orb.length * O_orb.length + 1 ≤ X * X * X * X + 1 := by
    have hOx : O_orb.length ≤ X := by omega
    gcongr
  have hsz : (((tupleOrbFastP f a 0).run O).map List.length).sum +
      (((guardedTupleOrbP f a t 1).run O).map List.length).sum +
      (((guardedTupleOrbP f a t 2).run O).map List.length).sum +
      (((guardedTupleOrbP f a t 3).run O).map List.length).sum +
      (((guardedTupleOrbP f a t 4).run O).map List.length).sum +
      (((guardedTupleOrbP f a t 5).run O).map List.length).sum +
      (((guardedTupleOrbP f a t 6).run O).map List.length).sum + 1 ≤
      s0 * (X + 3) ^ s0 + s1 * (X + 3) ^ s1 + s2 * (X + 3) ^ s2 +
        s3 * (X + 3) ^ s3 + s4 * (X + 3) ^ s4 + s5 * (X + 3) ^ s5 +
        s6 * (X + 3) ^ s6 + 1 := by omega
  have hstep := (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right (K₀ * 3 ^ K₀)
    (Nat.mul_le_mul hO4 hsz))
  simp only [C, Prog.cost_pure', add_zero] at hstep ⊢
  omega

/-! ### Part 4C: Lemma B block-system resolvents with separating symmetric block function `θ_B` -/

/-- Linear tuple expression `θ_{c₀, ω} = ∑_{j=0}^{t-1} c₀^j X_{ω j}`. -/
def tupleLinearE (n t : ℕ) (c₀ : ℕ) (ω : Fin t ↪ Fin n) : SExpr n :=
  SExpr.sumE ((List.finRange t).map fun j => SExpr.mul (.const ((c₀ : ℤ) ^ j.1)) (.var (ω j)))

/-- Separating symmetric block product `θ_B = ∏_{ω ∈ B} (c₁ - θ_{c₀, ω})`. -/
def blockSymE (n t : ℕ) (c₀ : ℕ) (c₁ : ℤ) (B : List (Fin t ↪ Fin n)) : SExpr n :=
  SExpr.prodE (B.map fun ω => SExpr.sub (.const c₁) (tupleLinearE n t c₀ ω))

/-- Straight-line program for `θ_B = ∏_{ω ∈ B} (c₁ - θ_{c₀, ω})`. -/
def blockSymSLP (n t : ℕ) (c₀ : ℕ) (c₁ : ℤ) (B : List (Fin t ↪ Fin n)) : SLP n :=
  (blockSymE n t c₀ c₁ B).toSLP

theorem eval_tupleLinearE {R : Type*} [CommRing R] {n t : ℕ} (c₀ : ℕ)
    (ω : Fin t ↪ Fin n) (x : Fin n → R) :
    (tupleLinearE n t c₀ ω).eval x = ∑ j : Fin t, (c₀ : R) ^ j.1 * x (ω j) := by
  unfold tupleLinearE
  rw [SExpr.eval_sumE, List.map_map]
  have hmap : ((List.finRange t).map (SExpr.eval x ∘ fun j =>
      SExpr.mul (.const ((c₀ : ℤ) ^ j.1)) (.var (ω j)))) =
      (List.finRange t).map fun j => (c₀ : R) ^ j.1 * x (ω j) := by
    refine List.map_congr_left fun j _ => ?_
    simp [SExpr.eval]
  rw [hmap, ← sum_univ_eq_sum_finRange]

theorem slpVal_tupleLinearE {f : ℤ[X]} (ℓ : Labelling f) {t : ℕ} (c₀ : ℕ)
    (ω : Fin t ↪ Fin f.natDegree) :
    slpVal ℓ (tupleLinearE f.natDegree t c₀ ω).toSLP =
      ∑ j : Fin t, (c₀ : ℂ) ^ j.1 * (ℓ (ω j) : ℂ) := by
  unfold slpVal
  rw [SExpr.eval_toSLP, eval_tupleLinearE]

theorem slpVal_blockSymSLP {f : ℤ[X]} (ℓ : Labelling f) {t : ℕ} (c₀ : ℕ) (c₁ : ℤ)
    (B : List (Fin t ↪ Fin f.natDegree)) :
    slpVal ℓ (blockSymSLP f.natDegree t c₀ c₁ B) =
      (B.map fun ω => (c₁ : ℂ) - slpVal ℓ (tupleLinearE f.natDegree t c₀ ω).toSLP).prod := by
  unfold blockSymSLP blockSymE slpVal
  rw [SExpr.eval_toSLP, SExpr.eval_prodE, List.map_map]
  congr 1
  refine List.map_congr_left fun ω _ => ?_
  simp only [Function.comp_def, SExpr.eval, SExpr.eval_toSLP]

theorem slpVal_relabel_blockSymSLP {f : ℤ[X]} (ℓ : Labelling f) {t : ℕ} (c₀ : ℕ) (c₁ : ℤ)
    (B : List (Fin t ↪ Fin f.natDegree)) (π : Perm (Fin f.natDegree)) :
    slpVal ℓ ((blockSymSLP f.natDegree t c₀ c₁ B).relabel π) =
      slpVal ℓ (blockSymSLP f.natDegree t c₀ c₁ (B.map fun ω => ω.trans π.toEmbedding)) := by
  change ((blockSymSLP f.natDegree t c₀ c₁ B).relabel π).eval (fun i => (ℓ i : ℂ)) =
    (blockSymSLP f.natDegree t c₀ c₁ (B.map fun ω => ω.trans π.toEmbedding)).eval
      (fun i => (ℓ i : ℂ))
  rw [eval_relabel_eq]
  unfold blockSymSLP blockSymE
  rw [SExpr.eval_toSLP, SExpr.eval_toSLP]
  rw [SExpr.eval_prodE, SExpr.eval_prodE, List.map_map, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun ω _ => ?_
  simp only [Function.comp_def, SExpr.eval, eval_tupleLinearE]
  rfl

theorem slpVal_blockSymSLP_perm_eq {f : ℤ[X]} (ℓ : Labelling f) {t : ℕ} (c₀ : ℕ) (c₁ : ℤ)
    {B₁ B₂ : List (Fin t ↪ Fin f.natDegree)} (h1 : B₁.Nodup) (h2 : B₂.Nodup)
    (heqv : ∀ ω, ω ∈ B₁ ↔ ω ∈ B₂) :
    slpVal ℓ (blockSymSLP f.natDegree t c₀ c₁ B₁) =
      slpVal ℓ (blockSymSLP f.natDegree t c₀ c₁ B₂) := by
  rw [slpVal_blockSymSLP, slpVal_blockSymSLP]
  exact ((List.perm_ext_iff_of_nodup h1 h2).2 heqv |>.map _).prod_eq

theorem tupleLinear_sep_exists {f : ℤ[X]} (ℓ : Labelling f) (t : ℕ)
    (O_orb : List (Fin t ↪ Fin f.natDegree)) :
    ∃ c₀ ∈ (List.range (O_orb.length ^ 2 * t + 1)).map (· + 1),
      ∀ ω₁ ∈ O_orb, ∀ ω₂ ∈ O_orb,
        slpVal ℓ (tupleLinearE f.natDegree t c₀ ω₁).toSLP =
          slpVal ℓ (tupleLinearE f.natDegree t c₀ ω₂).toSLP → ω₁ = ω₂ := by
  let pairs := (O_orb.flatMap fun ω₁ => O_orb.map fun ω₂ => (ω₁, ω₂)).filter fun p =>
    decide (p.1 ≠ p.2)
  let polyOf : (Fin t ↪ Fin f.natDegree) × (Fin t ↪ Fin f.natDegree) → ℂ[X] := fun p =>
    ∑ j : Fin t, C (((ℓ (p.1 j) : ℂ) - (ℓ (p.2 j) : ℂ))) * X ^ j.1
  have hne0 : ∀ p ∈ pairs, polyOf p ≠ 0 := by
    intro p hp
    simp only [pairs, List.mem_filter, List.mem_flatMap, List.mem_map, decide_eq_true_eq] at hp
    have hne : p.1 ≠ p.2 := hp.2
    have hj : ∃ j : Fin t, p.1 j ≠ p.2 j := by
      by_contra hall
      push Not at hall
      exact hne (Function.Embedding.ext hall)
    obtain ⟨j₀, hj₀⟩ := hj
    intro h0
    have hcoeff_sum : ∀ s : Finset (Fin t),
        (∑ j ∈ s, C (((ℓ (p.1 j) : ℂ) - (ℓ (p.2 j) : ℂ))) * X ^ j.1).coeff j₀.1 =
          ∑ j ∈ s, (C (((ℓ (p.1 j) : ℂ) - (ℓ (p.2 j) : ℂ))) * X ^ j.1).coeff j₀.1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ihs => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ihs]
    have hcoeff := congrArg (fun q : ℂ[X] => q.coeff j₀.1) h0
    dsimp only [polyOf] at hcoeff
    rw [hcoeff_sum, Polynomial.coeff_zero] at hcoeff
    simp only [Polynomial.coeff_C_mul_X_pow] at hcoeff
    rw [Finset.sum_eq_single j₀] at hcoeff
    · simp only [↓reduceIte] at hcoeff
      have : (ℓ (p.1 j₀) : ℂ) = (ℓ (p.2 j₀) : ℂ) := sub_eq_zero.1 hcoeff
      exact hj₀ (ℓ.injective (Subtype.ext this))
    · intro j _ hjne
      have hne1 : j₀.1 ≠ j.1 := fun h => hjne (Fin.ext h.symm)
      simp [hne1]
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  have hdeg : ∀ p ∈ pairs, (polyOf p).natDegree ≤ t := by
    intro p _
    refine (natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun j _ => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt j.2)
  let bad : Finset ℂ := pairs.toFinset.biUnion fun p => (polyOf p).roots.toFinset
  have hbad_card : bad.card ≤ O_orb.length ^ 2 * t := by
    calc bad.card
        ≤ ∑ p ∈ pairs.toFinset, ((polyOf p).roots.toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ p ∈ pairs.toFinset, t := Finset.sum_le_sum fun p hp => by
          have hp' : p ∈ pairs := List.mem_toFinset.1 hp
          exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (hdeg p hp'))
      _ = pairs.toFinset.card * t := by simp
      _ ≤ pairs.length * t := Nat.mul_le_mul_right t (List.toFinset_card_le pairs)
      _ ≤ (O_orb.length * O_orb.length) * t := by
          refine Nat.mul_le_mul_right t ((List.length_filter_le _ _).trans ?_)
          have hlen : (O_orb.flatMap fun ω₁ => O_orb.map fun ω₂ => (ω₁, ω₂)).length =
              O_orb.length * O_orb.length := by
            induction O_orb with
            | nil => simp
            | cons x xs ih => simp [List.length_flatMap]; ring
          omega
      _ = O_orb.length ^ 2 * t := by ring
  let cands := (List.range (O_orb.length ^ 2 * t + 1)).map (· + 1)
  let candsC : Finset ℂ := (cands.map fun c : ℕ => (c : ℂ)).toFinset
  have hcands_card : candsC.card = O_orb.length ^ 2 * t + 1 := by
    have hnd : (cands.map fun c : ℕ => (c : ℂ)).Nodup := by
      refine List.Nodup.map (fun a b h => Nat.cast_injective h) ?_
      exact List.Nodup.map (fun a b h => by omega) List.nodup_range
    rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_map, List.length_range]
  have hex : ∃ z ∈ candsC, z ∉ bad := by
    by_contra hnone
    push Not at hnone
    have hle := Finset.card_le_card hnone
    omega
  obtain ⟨z, hzC, hzbad⟩ := hex
  simp only [candsC, List.mem_toFinset, List.mem_map] at hzC
  obtain ⟨c₀, hc₀, rfl⟩ := hzC
  refine ⟨c₀, hc₀, fun ω₁ h1 ω₂ h2 heq => ?_⟩
  by_contra hne
  have hmem : (ω₁, ω₂) ∈ pairs := by
    simp only [pairs, List.mem_filter, List.mem_flatMap, List.mem_map, decide_eq_true_eq]
    exact ⟨⟨ω₁, h1, ω₂, h2, rfl⟩, hne⟩
  have hroot : ((c₀ : ℂ) ∈ (polyOf (ω₁, ω₂)).roots) := by
    have heval_sum : ∀ s : Finset (Fin t),
        eval (c₀ : ℂ) (∑ j ∈ s, C ((ℓ (ω₁ j) : ℂ) - (ℓ (ω₂ j) : ℂ)) * X ^ j.1) =
          ∑ j ∈ s, eval (c₀ : ℂ) (C ((ℓ (ω₁ j) : ℂ) - (ℓ (ω₂ j) : ℂ)) * X ^ j.1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ihs => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ihs]
    rw [mem_roots (hne0 _ hmem), IsRoot]
    dsimp only [polyOf]
    rw [heval_sum]
    have hsub : ∑ j : Fin t, eval (c₀ : ℂ) (C ((ℓ (ω₁ j) : ℂ) - (ℓ (ω₂ j) : ℂ)) * X ^ j.1) =
        slpVal ℓ (tupleLinearE f.natDegree t c₀ ω₁).toSLP -
          slpVal ℓ (tupleLinearE f.natDegree t c₀ ω₂).toSLP := by
      rw [slpVal_tupleLinearE, slpVal_tupleLinearE, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [eval_mul, eval_C, eval_pow, eval_X]
      ring
    rw [hsub, heq, sub_self]
  exact hzbad (Finset.mem_biUnion.2 ⟨(ω₁, ω₂), List.mem_toFinset.2 hmem, Multiset.mem_toFinset.2 hroot⟩)

theorem blockSym_sep_exists {f : ℤ[X]} (ℓ : Labelling f) {t : ℕ}
    (O_orb : List (Fin t ↪ Fin f.natDegree))
    (parts : List (List (Fin t ↪ Fin f.natDegree)))
    (hne : ∀ B ∈ parts, B ≠ []) (hnd : ∀ B ∈ parts, B.Nodup)
    (hsub : ∀ B ∈ parts, ∀ ω ∈ B, ω ∈ O_orb)
    (hdisj : ∀ i j : Fin parts.length, i ≠ j → ∀ ω, ω ∈ parts.get i → ω ∈ parts.get j → False)
    (c₀ : ℕ) (hc₀ : ∀ ω₁ ∈ O_orb, ∀ ω₂ ∈ O_orb,
      slpVal ℓ (tupleLinearE f.natDegree t c₀ ω₁).toSLP =
        slpVal ℓ (tupleLinearE f.natDegree t c₀ ω₂).toSLP → ω₁ = ω₂) :
    ∃ c₁ ∈ (List.range (parts.length ^ 2 * O_orb.length + 1)).map (fun k => ((k + 1 : ℕ) : ℤ)),
      Function.Injective fun i : Fin parts.length =>
        slpVal ℓ (blockSymSLP f.natDegree t c₀ c₁ (parts.get i)) := by
  let v : (Fin t ↪ Fin f.natDegree) → ℂ := fun ω =>
    slpVal ℓ (tupleLinearE f.natDegree t c₀ ω).toSLP
  let Pblock : List (Fin t ↪ Fin f.natDegree) → ℂ[X] := fun B =>
    (B.map fun ω => X - C (v ω)).prod
  have hP_eval : ∀ B (z : ℂ), (Pblock B).eval z = (B.map fun ω => z - v ω).prod := by
    intro B z
    induction B with
    | nil => simp [Pblock]
    | cons ω B ih => simp [Pblock, eval_mul, eval_sub, eval_X, eval_C, ih]
  have hP_deg_all : ∀ L : List (Fin t ↪ Fin f.natDegree), (Pblock L).natDegree ≤ L.length := by
    intro L
    unfold Pblock
    induction L with
    | nil => simp
    | cons ω L ih =>
      change ((X - C (v ω)) * (L.map fun ω => X - C (v ω)).prod).natDegree ≤ L.length + 1
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_X_sub_C, Nat.add_comm 1 _]
      exact Nat.add_le_add_right ih 1
  have hP_deg : ∀ B ∈ parts, (Pblock B).natDegree ≤ O_orb.length := by
    intro B hB
    have h1 := hP_deg_all B
    have h2 : B.length ≤ O_orb.length := by
      have hc : B.toFinset ⊆ O_orb.toFinset := fun ω hω =>
        List.mem_toFinset.2 (hsub B hB ω (List.mem_toFinset.1 hω))
      calc B.length = B.toFinset.card := (List.toFinset_card_of_nodup (hnd B hB)).symm
        _ ≤ O_orb.toFinset.card := Finset.card_le_card hc
        _ ≤ O_orb.length := List.toFinset_card_le O_orb
    omega
  let idxPairs := (List.finRange parts.length).flatMap fun i =>
    ((List.finRange parts.length).filter fun j => decide (i ≠ j)).map fun j => (i, j)
  let polyDiff : Fin parts.length × Fin parts.length → ℂ[X] := fun ij =>
    Pblock (parts.get ij.1) - Pblock (parts.get ij.2)
  have hne0 : ∀ ij ∈ idxPairs, polyDiff ij ≠ 0 := by
    intro ij hij h0
    simp only [idxPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq] at hij
    rcases hij with ⟨i, j, hij, rfl⟩
    have hBi : parts.get i ∈ parts := List.get_mem _ _
    have hBj : parts.get j ∈ parts := List.get_mem _ _
    obtain ⟨ω₀, hω₀⟩ := List.exists_mem_of_ne_nil (parts.get i) (hne _ hBi)
    have hev := congrArg (fun q : ℂ[X] => q.eval (v ω₀)) h0
    simp only [polyDiff, eval_sub, eval_zero, hP_eval] at hev
    have h1 : ((parts.get i).map fun ω => v ω₀ - v ω).prod = 0 :=
      List.prod_eq_zero (List.mem_map.2 ⟨ω₀, hω₀, sub_self _⟩)
    rw [h1, zero_sub, neg_eq_zero, List.prod_eq_zero_iff, List.mem_map] at hev
    obtain ⟨ω, hω, hveq⟩ := hev
    have hω₀O : ω₀ ∈ O_orb := hsub _ hBi ω₀ hω₀
    have hωO : ω ∈ O_orb := hsub _ hBj ω hω
    have heqω : ω₀ = ω := hc₀ ω₀ hω₀O ω hωO (sub_eq_zero.1 hveq)
    subst heqω
    exact hdisj i j hij ω₀ hω₀ hω
  let bad : Finset ℂ := idxPairs.toFinset.biUnion fun ij => (polyDiff ij).roots.toFinset
  have hbad_card : bad.card ≤ parts.length ^ 2 * O_orb.length := by
    calc bad.card
        ≤ ∑ ij ∈ idxPairs.toFinset, ((polyDiff ij).roots.toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ ij ∈ idxPairs.toFinset, O_orb.length := Finset.sum_le_sum fun ij hij => by
          have hij' := List.mem_toFinset.1 hij
          have hdeg : (polyDiff ij).natDegree ≤ O_orb.length :=
            (natDegree_sub_le _ _).trans (max_le (hP_deg _ (List.get_mem _ _)) (hP_deg _ (List.get_mem _ _)))
          exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg)
      _ = idxPairs.toFinset.card * O_orb.length := by simp
      _ ≤ idxPairs.length * O_orb.length := Nat.mul_le_mul_right _ (List.toFinset_card_le _)
      _ ≤ (parts.length * parts.length) * O_orb.length := by
          refine Nat.mul_le_mul_right _ ?_
          have hlen : ∀ l : List (Fin parts.length),
              (l.flatMap fun i => ((List.finRange parts.length).filter fun j => decide (i ≠ j)).map
                fun j => (i, j)).length ≤ l.length * parts.length := by
            intro l
            induction l with
            | nil => simp
            | cons x xs ih =>
              simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
                Nat.succ_mul]
              have hle : ((List.finRange parts.length).filter fun j => decide (x ≠ j)).length ≤ parts.length :=
                (List.length_filter_le _ _).trans (by simp)
              omega
          have hfin := hlen (List.finRange parts.length)
          simp only [List.length_finRange] at hfin
          exact hfin
      _ = parts.length ^ 2 * O_orb.length := by ring
  let cands := (List.range (parts.length ^ 2 * O_orb.length + 1)).map fun k => ((k + 1 : ℕ) : ℤ)
  let candsC : Finset ℂ := (cands.map fun c : ℤ => (c : ℂ)).toFinset
  have hcands_card : candsC.card = parts.length ^ 2 * O_orb.length + 1 := by
    have hnd : (cands.map fun c : ℤ => (c : ℂ)).Nodup := by
      refine List.Nodup.map (fun a b h => Int.cast_injective h) ?_
      exact List.Nodup.map (fun a b h => by omega) List.nodup_range
    rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_map, List.length_range]
  have hex : ∃ z ∈ candsC, z ∉ bad := by
    by_contra hnone
    push Not at hnone
    have hle := Finset.card_le_card hnone
    omega
  obtain ⟨z, hzC, hzbad⟩ := hex
  simp only [candsC, List.mem_toFinset, List.mem_map] at hzC
  obtain ⟨c₁, hc₁, rfl⟩ := hzC
  refine ⟨c₁, hc₁, fun i j heq => ?_⟩
  by_contra hij
  have hmem : (i, j) ∈ idxPairs := by
    simp only [idxPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq]
    exact ⟨i, j, hij, rfl⟩
  have hroot : (c₁ : ℂ) ∈ (polyDiff (i, j)).roots := by
    rw [mem_roots (hne0 _ hmem), IsRoot]
    simp only [polyDiff, eval_sub, hP_eval]
    dsimp only [v]
    change slpVal ℓ (blockSymSLP f.natDegree t c₀ c₁ (parts.get i)) =
      slpVal ℓ (blockSymSLP f.natDegree t c₀ c₁ (parts.get j)) at heq
    rw [← slpVal_blockSymSLP ℓ c₀ c₁ (parts.get i), ← slpVal_blockSymSLP ℓ c₀ c₁ (parts.get j),
      heq, sub_self]
  exact hzbad (Finset.mem_biUnion.2 ⟨(i, j), List.mem_toFinset.2 hmem, Multiset.mem_toFinset.2 hroot⟩)

theorem nat_size_pow_le (a k : ℕ) : Nat.size (a ^ k) ≤ k * a + 1 := by
  have ha : a < 2 ^ a := Nat.lt_two_pow_self
  have hle : a ^ k < 2 ^ (k * a + 1) := by
    have h1 : a ^ k ≤ (2 ^ a) ^ k := Nat.pow_le_pow_left ha.le k
    rw [← pow_mul, mul_comm a k] at h1
    exact lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))
  exact Nat.size_le.2 hle

theorem slpMeasure_blockSymSLP_le {n t : ℕ} (c₀ : ℕ) (c₁ : ℤ)
    (B : List (Fin t ↪ Fin n)) :
    slpMeasure (blockSymSLP n t c₀ c₁ B) ≤
      B.length * (t * (t * c₀ + 13) + c₁.natAbs + 16) + 4 := by
  unfold slpMeasure blockSymSLP
  have hnd_lin : ∀ ω : Fin t ↪ Fin n, (tupleLinearE n t c₀ ω).nodes ≤ 4 * t + 1 := by
    intro ω
    unfold tupleLinearE
    rw [SExpr.nodes_sumE]
    have h1 := SExpr.sum_map_le ((List.finRange t).map fun j =>
        SExpr.mul (.const ((c₀ : ℤ) ^ j.1)) (.var (ω j)))
      (fun (y : SExpr n) => y.nodes + 1) 4 fun y hy => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
        simp [SExpr.nodes]
    rw [List.length_map, List.length_finRange] at h1
    omega
  have hcb_lin : ∀ ω : Fin t ↪ Fin n, (tupleLinearE n t c₀ ω).cbits ≤ t * (t * c₀ + 4) + 1 := by
    intro ω
    unfold tupleLinearE
    rw [SExpr.cbits_sumE]
    have h1 := SExpr.sum_map_le ((List.finRange t).map fun j =>
        SExpr.mul (.const ((c₀ : ℤ) ^ j.1)) (.var (ω j)))
      SExpr.cbits (t * c₀ + 4) fun y hy => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
        simp only [SExpr.cbits, add_zero]
        have hbl : bitLen ((c₀ : ℤ) ^ j.1) ≤ t * c₀ + 3 := by
          unfold bitLen
          rw [Int.natAbs_pow, Int.natAbs_natCast]
          have hj : j.1 ≤ t := Nat.le_of_lt j.2
          have hmul : j.1 * c₀ ≤ t * c₀ := Nat.mul_le_mul_right c₀ hj
          have hs := nat_size_pow_le c₀ j.1
          omega
        omega
    rw [List.length_map, List.length_finRange] at h1
    omega
  have hsz : ((blockSymE n t c₀ c₁ B).toSLP).size ≤
      B.length * (t * (t * c₀ + 12) + c₁.natAbs + 12) + 3 := by
    have hn := SExpr.sum_map_le (B.map fun ω => SExpr.sub (.const c₁) (tupleLinearE n t c₀ ω))
      (fun (y : SExpr n) => y.nodes + 1) (4 * t + 4) fun y hy => by
        obtain ⟨ω, -, rfl⟩ := List.mem_map.1 hy
        simp only [SExpr.nodes]
        have := hnd_lin ω; omega
    have hc := SExpr.sum_map_le (B.map fun ω => SExpr.sub (.const c₁) (tupleLinearE n t c₀ ω))
      SExpr.cbits (t * (t * c₀ + 4) + c₁.natAbs + 4) fun y hy => by
        obtain ⟨ω, -, rfl⟩ := List.mem_map.1 hy
        simp only [SExpr.cbits]
        have := hcb_lin ω
        have hbl : bitLen c₁ ≤ c₁.natAbs + 2 := (bitLen_le_natAbs_add_one c₁).trans (by omega)
        omega
    rw [List.length_map] at hn hc
    have hlin : B.length * (4 * t + 4) + B.length * (t * (t * c₀ + 4) + c₁.natAbs + 4) =
        B.length * (t * (t * c₀ + 8) + c₁.natAbs + 8) := by ring
    have hlin2 : B.length * (t * (t * c₀ + 8) + c₁.natAbs + 8) ≤
        B.length * (t * (t * c₀ + 12) + c₁.natAbs + 12) := by
      have htlin : t * (t * c₀ + 8) ≤ t * (t * c₀ + 12) := Nat.mul_le_mul_left t (by omega)
      exact Nat.mul_le_mul_left B.length (by omega)
    calc ((blockSymE n t c₀ c₁ B).toSLP).size
        = (List.map (fun y => y.nodes + 1) (B.map fun ω => SExpr.sub (.const c₁) (tupleLinearE n t c₀ ω))).sum + 1 +
            ((List.map SExpr.cbits (B.map fun ω => SExpr.sub (.const c₁) (tupleLinearE n t c₀ ω))).sum + 2) := by
            rw [SExpr.size_toSLP]; unfold blockSymE; rw [SExpr.nodes_prodE, SExpr.cbits_prodE]
      _ ≤ B.length * (4 * t + 4) + 1 + (B.length * (t * (t * c₀ + 4) + c₁.natAbs + 4) + 2) := by omega
      _ = B.length * (t * (t * c₀ + 8) + c₁.natAbs + 8) + 3 := by rw [← hlin]; ring
      _ ≤ B.length * (t * (t * c₀ + 12) + c₁.natAbs + 12) + 3 := Nat.add_le_add_right hlin2 3
  have hdg : ((blockSymE n t c₀ c₁ B).toSLP).deg ≤ B.length * (t + 4) + 1 := by
    refine (SExpr.deg_toSLP_le _).trans ?_
    unfold blockSymE
    rw [SExpr.tdeg_prodE]
    have hd := SExpr.sum_map_le (B.map fun ω => SExpr.sub (.const c₁) (tupleLinearE n t c₀ ω))
      SExpr.tdeg (t + 4) fun y hy => by
        obtain ⟨ω, -, rfl⟩ := List.mem_map.1 hy
        simp only [SExpr.tdeg, tupleLinearE]
        have hsm := SExpr.tdeg_sumE_le ((List.finRange t).map fun j =>
            SExpr.mul (.const ((c₀ : ℤ) ^ j.1)) (.var (ω j))) 2 fun z hz => by
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 hz
          simp [SExpr.tdeg]
        rw [List.length_map, List.length_finRange] at hsm
        omega
    rw [List.length_map] at hd
    omega
  calc ((blockSymE n t c₀ c₁ B).toSLP).size + ((blockSymE n t c₀ c₁ B).toSLP).deg
      ≤ (B.length * (t * (t * c₀ + 12) + c₁.natAbs + 12) + 3) + (B.length * (t + 4) + 1) :=
        Nat.add_le_add hsz hdg
    _ = B.length * (t * (t * c₀ + 13) + c₁.natAbs + 16) + 4 := by ring

/-- Block system property on `t`-tuples of roots under `G`. -/
def IsTupleBlockSystem {n t : ℕ} (O_orb : List (Fin t ↪ Fin n))
    (parts : List (List (Fin t ↪ Fin n))) (G : Subgroup (Perm (Fin n))) : Prop :=
  (∀ B ∈ parts, B ≠ []) ∧
  (∀ B ∈ parts, B.Nodup) ∧
  (∀ B ∈ parts, ∀ ω ∈ B, ω ∈ O_orb) ∧
  (∀ i j : Fin parts.length, i ≠ j → ∀ ω, ω ∈ parts.get i → ω ∈ parts.get j → False) ∧
  (∀ π ∈ G, ∀ i : Fin parts.length, ∃ j : Fin parts.length,
    ∀ ω, ω ∈ parts.get j ↔ ∃ ω₀ ∈ parts.get i, ω = ω₀.trans π.toEmbedding)

/-- Computable induced permutation of `Fin parts.length` from `π : Perm (Fin n)` preserving `parts`. -/
def permOnTupleBlocks {n t : ℕ} {parts : List (List (Fin t ↪ Fin n))}
    (hne : ∀ B ∈ parts, B ≠ [])
    (hdisj : ∀ i j : Fin parts.length, i ≠ j → ∀ ω, ω ∈ parts.get i → ω ∈ parts.get j → False)
    (π : Perm (Fin n))
    (hpres : ∀ i : Fin parts.length, ∃ j : Fin parts.length,
      ∀ ω, ω ∈ parts.get j ↔ ∃ ω₀ ∈ parts.get i, ω = ω₀.trans π.toEmbedding)
    (hpresInv : ∀ j : Fin parts.length, ∃ i : Fin parts.length,
      ∀ ω, ω ∈ parts.get i ↔ ∃ ω₁ ∈ parts.get j, ω = ω₁.trans π⁻¹.toEmbedding) :
    Perm (Fin parts.length) :=
  let toIdx : Fin parts.length → Fin parts.length := fun i =>
    let ω₀ := (parts.get i).head (hne _ (List.get_mem _ _))
    ((List.finRange parts.length).find? fun j => decide (ω₀.trans π.toEmbedding ∈ parts.get j)).getD i
  let invIdx : Fin parts.length → Fin parts.length := fun j =>
    let ω₁ := (parts.get j).head (hne _ (List.get_mem _ _))
    ((List.finRange parts.length).find? fun i => decide (ω₁.trans π⁻¹.toEmbedding ∈ parts.get i)).getD j
  have hto : ∀ i j : Fin parts.length,
      (∀ ω, ω ∈ parts.get j ↔ ∃ ω₀ ∈ parts.get i, ω = ω₀.trans π.toEmbedding) →
      toIdx i = j := by
    intro i j hj
    dsimp only [toIdx]
    set ω₀ := (parts.get i).head (hne _ (List.get_mem _ _))
    have hω₀ : ω₀ ∈ parts.get i := List.head_mem _
    have hmem : ω₀.trans π.toEmbedding ∈ parts.get j := (hj _).2 ⟨ω₀, hω₀, rfl⟩
    cases hfind : (List.finRange parts.length).find? fun j' =>
        decide (ω₀.trans π.toEmbedding ∈ parts.get j') with
    | none =>
      exfalso
      have hall := List.find?_eq_none.1 hfind j (List.mem_finRange j)
      simp only [decide_eq_true_eq] at hall
      exact hall hmem
    | some j' =>
      simp only [Option.getD_some]
      have hj'mem : ω₀.trans π.toEmbedding ∈ parts.get j' := by
        have := List.find?_some hfind
        simpa using this
      by_contra hne_j
      exact hdisj j' j hne_j _ hj'mem hmem
  have hinv : ∀ j i : Fin parts.length,
      (∀ ω, ω ∈ parts.get i ↔ ∃ ω₁ ∈ parts.get j, ω = ω₁.trans π⁻¹.toEmbedding) →
      invIdx j = i := by
    intro j i hi
    dsimp only [invIdx]
    set ω₁ := (parts.get j).head (hne _ (List.get_mem _ _))
    have hω₁ : ω₁ ∈ parts.get j := List.head_mem _
    have hmem : ω₁.trans π⁻¹.toEmbedding ∈ parts.get i := (hi _).2 ⟨ω₁, hω₁, rfl⟩
    cases hfind : (List.finRange parts.length).find? fun i' =>
        decide (ω₁.trans π⁻¹.toEmbedding ∈ parts.get i') with
    | none =>
      exfalso
      have hall := List.find?_eq_none.1 hfind i (List.mem_finRange i)
      simp only [decide_eq_true_eq] at hall
      exact hall hmem
    | some i' =>
      simp only [Option.getD_some]
      have hi'mem : ω₁.trans π⁻¹.toEmbedding ∈ parts.get i' := by
        have := List.find?_some hfind
        simpa using this
      by_contra hne_i
      exact hdisj i' i hne_i _ hi'mem hmem
  { toFun := toIdx
    invFun := invIdx
    left_inv := fun i => by
      obtain ⟨j, hj⟩ := hpres i
      rw [hto i j hj]
      obtain ⟨i', hi'⟩ := hpresInv j
      rw [hinv j i' hi']
      obtain ⟨ω₀, hω₀⟩ := List.exists_mem_of_ne_nil (parts.get i) (hne _ (List.get_mem _ _))
      have hmem1 : ω₀.trans π.toEmbedding ∈ parts.get j := (hj _).2 ⟨ω₀, hω₀, rfl⟩
      have hmem2 : (ω₀.trans π.toEmbedding).trans π⁻¹.toEmbedding ∈ parts.get i' :=
        (hi' _).2 ⟨_, hmem1, rfl⟩
      have heq : (ω₀.trans π.toEmbedding).trans π⁻¹.toEmbedding = ω₀ := by
        ext a; exact congrArg Fin.val (π.symm_apply_apply _)
      rw [heq] at hmem2
      by_contra hne_i
      exact hdisj i' i hne_i ω₀ hmem2 hω₀
    right_inv := fun j => by
      obtain ⟨i, hi⟩ := hpresInv j
      rw [hinv j i hi]
      obtain ⟨j', hj'⟩ := hpres i
      rw [hto i j' hj']
      obtain ⟨ω₁, hω₁⟩ := List.exists_mem_of_ne_nil (parts.get j) (hne _ (List.get_mem _ _))
      have hmem1 : ω₁.trans π⁻¹.toEmbedding ∈ parts.get i := (hi _).2 ⟨ω₁, hω₁, rfl⟩
      have hmem2 : (ω₁.trans π⁻¹.toEmbedding).trans π.toEmbedding ∈ parts.get j' :=
        (hj' _).2 ⟨_, hmem1, rfl⟩
      have heq : (ω₁.trans π⁻¹.toEmbedding).trans π.toEmbedding = ω₁ := by
        ext a; exact congrArg Fin.val (π.apply_symm_apply _)
      rw [heq] at hmem2
      by_contra hne_j
      exact hdisj j' j hne_j ω₁ hmem2 hω₁ }

theorem permOnTupleBlocks_spec {n t : ℕ} {parts : List (List (Fin t ↪ Fin n))}
    (hne : ∀ B ∈ parts, B ≠ [])
    (hdisj : ∀ i j : Fin parts.length, i ≠ j → ∀ ω, ω ∈ parts.get i → ω ∈ parts.get j → False)
    (π : Perm (Fin n))
    (hpres : ∀ i : Fin parts.length, ∃ j : Fin parts.length,
      ∀ ω, ω ∈ parts.get j ↔ ∃ ω₀ ∈ parts.get i, ω = ω₀.trans π.toEmbedding)
    (hpresInv : ∀ j : Fin parts.length, ∃ i : Fin parts.length,
      ∀ ω, ω ∈ parts.get i ↔ ∃ ω₁ ∈ parts.get j, ω = ω₁.trans π⁻¹.toEmbedding)
    (i : Fin parts.length) (ω : Fin t ↪ Fin n) :
    ω ∈ parts.get (permOnTupleBlocks hne hdisj π hpres hpresInv i) ↔
      ∃ ω₀ ∈ parts.get i, ω = ω₀.trans π.toEmbedding := by
  obtain ⟨j, hj⟩ := hpres i
  have hto : permOnTupleBlocks hne hdisj π hpres hpresInv i = j := by
    change ((List.finRange parts.length).find? _).getD i = j
    set ω₀ := (parts.get i).head (hne _ (List.get_mem _ _))
    have hω₀ : ω₀ ∈ parts.get i := List.head_mem _
    have hmem : ω₀.trans π.toEmbedding ∈ parts.get j := (hj _).2 ⟨ω₀, hω₀, rfl⟩
    cases hfind : (List.finRange parts.length).find? fun j' =>
        decide (ω₀.trans π.toEmbedding ∈ parts.get j') with
    | none =>
      exfalso
      have hall := List.find?_eq_none.1 hfind j (List.mem_finRange j)
      simp only [decide_eq_true_eq] at hall
      exact hall hmem
    | some j' =>
      simp only [Option.getD_some]
      have hj'mem : ω₀.trans π.toEmbedding ∈ parts.get j' := by
        have := List.find?_some hfind
        simpa using this
      by_contra hne_j
      exact hdisj j' j hne_j _ hj'mem hmem
  rw [hto]
  exact hj ω

/-- Lemma B block-system resolvent builder using `θ_B = ∏_{ω ∈ B} (c₁ - θ_{c₀, ω})` and
`labResFastP`.

Uncharged local steps:
* enumerating `(c₀, c₁)` pairs in `[1, |O|^2 t + 1] × [1, |parts|^2 |O| + 1]` and constructing
  `blockSymSLP f.natDegree t c₀ c₁ (parts.get i)` for each `i : Fin parts.length` (of size and
  degree polynomial in `|O|, |parts|, t`). -/
def lemmaBResolventsP (f : ℤ[X]) (a : List (ℚ × ℚ)) (t : ℕ)
    (O_orb : List (Fin t ↪ Fin f.natDegree))
    (parts : List (List (Fin t ↪ Fin f.natDegree))) :
    GProg (Option (ℕ × ℤ × ℤ[X] × List (ℚ × ℚ))) :=
  let c0s := (List.range (O_orb.length ^ 2 * t + 1)).map (· + 1)
  let c1s := (List.range (parts.length ^ 2 * O_orb.length + 1)).map fun k => ((k + 1 : ℕ) : ℤ)
  let cands := c0s.flatMap fun c₀ => c1s.map fun c₁ => (c₀, c₁)
  firstSomeM (fun p => do
    let E : Fin parts.length → SLP f.natDegree := fun i =>
      blockSymSLP f.natDegree t p.1 p.2 (parts.get i)
    let res ← labResFastP f a parts.length E
    pure (res.map fun hb => (p.1, p.2, hb.1, hb.2))) cands

theorem lemmaBResolventsP_stable {f : ℤ[X]} (ℓ : Labelling f) {t : ℕ}
    {O_orb : List (Fin t ↪ Fin f.natDegree)} {parts : List (List (Fin t ↪ Fin f.natDegree))}
    (hsys : IsTupleBlockSystem O_orb parts (GalLab f ℓ)) (c₀ : ℕ) (c₁ : ℤ) :
    ∀ π ∈ GalLab f ℓ,
      (Finset.univ.val.map fun i : Fin parts.length =>
        slpVal ℓ ((blockSymSLP f.natDegree t c₀ c₁ (parts.get i)).relabel π)) =
      Finset.univ.val.map fun i : Fin parts.length =>
        slpVal ℓ (blockSymSLP f.natDegree t c₀ c₁ (parts.get i)) := by
  intro π hπ
  obtain ⟨hne, hnd, _, hdisj, hpres⟩ := hsys
  let τ := permOnTupleBlocks hne hdisj π (hpres π hπ) (hpres π⁻¹ (Subgroup.inv_mem (GalLab f ℓ) hπ))
  have heq_fun : ∀ i : Fin parts.length,
      slpVal ℓ ((blockSymSLP f.natDegree t c₀ c₁ (parts.get i)).relabel π) =
        slpVal ℓ (blockSymSLP f.natDegree t c₀ c₁ (parts.get (τ i))) := by
    intro i
    rw [slpVal_relabel_blockSymSLP]
    refine slpVal_blockSymSLP_perm_eq ℓ c₀ c₁ ?_ (hnd _ (List.get_mem _ _)) fun ω => ?_
    · refine List.Nodup.map (fun ω₁ ω₂ h => ?_) (hnd _ (List.get_mem _ _))
      exact Function.Embedding.ext fun a =>
        π.injective (congrArg (fun e : Fin t ↪ Fin f.natDegree => e a) h)
    · simp only [List.mem_map]
      rw [permOnTupleBlocks_spec hne hdisj π (hpres π hπ)
        (hpres π⁻¹ (Subgroup.inv_mem (GalLab f ℓ) hπ)) i ω]
      constructor
      · rintro ⟨ω₀, hω₀, hω⟩; exact ⟨ω₀, hω₀, hω.symm⟩
      · rintro ⟨ω₀, hω₀, hω⟩; exact ⟨ω₀, hω₀, hω.symm⟩
  have hmap : (Finset.univ.val.map fun i : Fin parts.length =>
      slpVal ℓ ((blockSymSLP f.natDegree t c₀ c₁ (parts.get i)).relabel π)) =
      Finset.univ.val.map fun i : Fin parts.length =>
        slpVal ℓ (blockSymSLP f.natDegree t c₀ c₁ (parts.get (τ i))) := by
    congr 1; funext i; exact heq_fun i
  rw [hmap]
  have huniv : (Finset.univ : Finset (Fin parts.length)).val =
      (Finset.univ : Finset (Fin parts.length)).val.map τ := by
    have := congrArg Finset.val (Finset.map_univ_equiv τ)
    simp only [Finset.map_val] at this
    exact this.symm
  calc Finset.univ.val.map (fun i => slpVal ℓ (blockSymSLP f.natDegree t c₀ c₁ (parts.get (τ i))))
      = (Finset.univ.val.map τ).map fun i => slpVal ℓ (blockSymSLP f.natDegree t c₀ c₁ (parts.get i)) := by
          rw [Multiset.map_map]; rfl
    _ = Finset.univ.val.map fun i => slpVal ℓ (blockSymSLP f.natDegree t c₀ c₁ (parts.get i)) := by
          rw [← huniv]

theorem lemmaBResolventsP_sound {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) {t : ℕ}
    {O_orb : List (Fin t ↪ Fin f.natDegree)} {parts : List (List (Fin t ↪ Fin f.natDegree))}
    (hsys : IsTupleBlockSystem O_orb parts (GalLab f ℓ))
    {c₀ : ℕ} {c₁ : ℤ} {H : ℤ[X]} {b : List (ℚ × ℚ)}
    (hres : (lemmaBResolventsP f a t O_orb parts).run O = some (c₀, c₁, H, b)) :
    let E : Fin parts.length → SLP f.natDegree := fun i =>
      blockSymSLP f.natDegree t c₀ c₁ (parts.get i)
    ∃ (hv : Function.Injective (fun i => slpVal ℓ (E i)))
      (hH : H.map (Int.castRingHom ℂ) = ∏ i, (X - C (slpVal ℓ (E i)))),
      H.Monic ∧ (fQ H).Separable ∧ H.natDegree = parts.length ∧
      ApproxLabels b (fun i => slpVal ℓ (E i)) ∧
      LabelledBy (fQ H) b (labelOfProd hv hH) := by
  intro E
  unfold lemmaBResolventsP at hres
  obtain ⟨p, _, hp⟩ := firstSomeM_eq_some hres
  simp only [Prog.run_bind, Prog.run_pure'] at hp
  rcases Option.map_eq_some_iff.1 hp with ⟨hb, hrun, heq⟩
  have hp1 : p.1 = c₀ := congrArg Prod.fst heq
  have hp2 : p.2 = c₁ := congrArg (fun q => q.2.1) heq
  have hH1 : hb.1 = H := congrArg (fun q => q.2.2.1) heq
  have hb2 : hb.2 = b := congrArg (fun q => q.2.2.2) heq
  have hE : (fun i : Fin parts.length => blockSymSLP f.natDegree t p.1 p.2 (parts.get i)) = E := by
    funext i; simp only [E, hp1, hp2]
  have hl' : (labResFastP f a parts.length E).run O = some (H, b) := by
    have hhb : hb = (H, b) := Prod.ext hH1 hb2
    rw [← hE, hrun, hhb]
  have hstab := lemmaBResolventsP_stable ℓ hsys p.1 p.2
  rw [hp1, hp2] at hstab
  obtain ⟨hnone, hsome⟩ := labResFastP_spec hO hg parts.length E hstab
  obtain ⟨hH, happ⟩ := hsome H b hl'
  have hv : Function.Injective fun i => slpVal ℓ (E i) := by
    by_contra hninj
    have hbad := hnone.2 hninj
    rw [hl'] at hbad
    cases hbad
  exact ⟨hv, hH, monic_of_prod hH, separable_of_prod hv hH, natDegree_of_prod hH,
    happ, labelledBy_of_approx hv hH happ⟩

theorem lemmaBResolventsP_galois_hom {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) {t : ℕ}
    {O_orb : List (Fin t ↪ Fin f.natDegree)} {parts : List (List (Fin t ↪ Fin f.natDegree))}
    (hsys : IsTupleBlockSystem O_orb parts (GalLab f ℓ))
    {c₀ : ℕ} {c₁ : ℤ} {H : ℤ[X]} {b : List (ℚ × ℚ)}
    (hres : (lemmaBResolventsP f a t O_orb parts).run O = some (c₀, c₁, H, b)) :
    let E : Fin parts.length → SLP f.natDegree := fun i =>
      blockSymSLP f.natDegree t c₀ c₁ (parts.get i)
    ∃ (hv : Function.Injective (fun i => slpVal ℓ (E i)))
      (hH : H.map (Int.castRingHom ℂ) = ∏ i, (X - C (slpVal ℓ (E i)))),
      ∀ (π) (hπ : π ∈ GalLab f ℓ),
        let τ := permOnTupleBlocks hsys.1 hsys.2.2.2.1 π (hsys.2.2.2.2 π hπ)
          (hsys.2.2.2.2 π⁻¹ (Subgroup.inv_mem (GalLab f ℓ) hπ))
        let σ : Perm (Fin H.natDegree) :=
          Equiv.permCongr (finCongr (natDegree_of_prod hH)).symm τ
        σ ∈ GalLab H (labelOfProd hv hH) := by
  intro E
  obtain ⟨hv, hH, hmon, hsep, hdeg, -, -⟩ := lemmaBResolventsP_sound hO hg hsys hres
  refine ⟨hv, hH, fun π hπ => ?_⟩
  dsimp only
  set τ := permOnTupleBlocks hsys.1 hsys.2.2.2.1 π (hsys.2.2.2.2 π hπ)
    (hsys.2.2.2.2 π⁻¹ (Subgroup.inv_mem (GalLab f ℓ) hπ))
  set σ : Perm (Fin H.natDegree) := Equiv.permCongr (finCongr (natDegree_of_prod hH)).symm τ
  have : Fact (((fQ H).map (algebraMap ℚ ℂ)).Splits) := fact_splits_complex' _
  have : Fact (((fQ f).map (algebraMap ℚ ℂ)).Splits) := fact_splits_complex' _
  rw [GalLab, mem_galPermGroup_iff_rel]
  intro Q hQ
  let e := finCongr (natDegree_of_prod hH)
  let v : Fin parts.length → ℂ := fun j => slpVal ℓ (E j)
  let Q₀ : MvPolynomial (Fin parts.length) ℚ := MvPolynomial.rename e Q
  let Q₁ : MvPolynomial (Fin f.natDegree) ℚ :=
    MvPolynomial.bind₁ (fun j => (E j).toMvPolynomial.map (Int.castRingHom ℚ)) Q₀
  have hv_eq : ∀ j : Fin parts.length,
      MvPolynomial.aeval (fun k : Fin f.natDegree => (ℓ k : ℂ))
        ((E j).toMvPolynomial.map (Int.castRingHom ℚ)) = v j := by
    intro j
    change MvPolynomial.aeval (fun k : Fin f.natDegree => (ℓ k : ℂ))
        ((E j).toMvPolynomial.map (algebraMap ℤ ℚ)) = v j
    rw [MvPolynomial.aeval_map_algebraMap]
    change MvPolynomial.aeval (fun k => (ℓ k : ℂ)) (E j).toMvPolynomial = slpVal ℓ (E j)
    rw [SLP.aeval_toMvPolynomial]; rfl
  have hv_relabel : ∀ j : Fin parts.length,
      MvPolynomial.aeval (fun k : Fin f.natDegree => (ℓ (π k) : ℂ))
        ((E j).toMvPolynomial.map (Int.castRingHom ℚ)) = v (τ j) := by
    intro j
    change MvPolynomial.aeval (fun k : Fin f.natDegree => (ℓ (π k) : ℂ))
        ((E j).toMvPolynomial.map (algebraMap ℤ ℚ)) = v (τ j)
    rw [MvPolynomial.aeval_map_algebraMap]
    have hval : slpVal ℓ ((E j).relabel π) = v (τ j) := by
      change slpVal ℓ ((blockSymSLP f.natDegree t c₀ c₁ (parts.get j)).relabel π) =
        slpVal ℓ (blockSymSLP f.natDegree t c₀ c₁ (parts.get (τ j)))
      rw [slpVal_relabel_blockSymSLP]
      refine slpVal_blockSymSLP_perm_eq ℓ c₀ c₁ ?_ (hsys.2.1 _ (List.get_mem _ _)) fun ω => ?_
      · refine List.Nodup.map (fun ω₁ ω₂ h => ?_) (hsys.2.1 _ (List.get_mem _ _))
        exact Function.Embedding.ext fun a =>
          π.injective (congrArg (fun u : Fin t ↪ Fin f.natDegree => u a) h)
      · simp only [List.mem_map]
        rw [permOnTupleBlocks_spec hsys.1 hsys.2.2.2.1 π (hsys.2.2.2.2 π hπ)
          (hsys.2.2.2.2 π⁻¹ (Subgroup.inv_mem (GalLab f ℓ) hπ)) j ω]
        exact ⟨fun ⟨ω₀, h1, h2⟩ => ⟨ω₀, h1, h2.symm⟩, fun ⟨ω₀, h1, h2⟩ => ⟨ω₀, h1, h2.symm⟩⟩
    rw [← hval, slpVal_relabel]
    change MvPolynomial.aeval (fun k => (ℓ (π k) : ℂ)) (E j).toMvPolynomial =
      (E j).eval (fun k => (ℓ (π k) : ℂ))
    rw [SLP.aeval_toMvPolynomial]
  have hQ0 : MvPolynomial.aeval v Q₀ = 0 := by
    rw [← hQ]
    simp only [Q₀, MvPolynomial.aeval_rename]
    congr 1
  have hQ1 : MvPolynomial.aeval (fun k : Fin f.natDegree => (ℓ k : ℂ)) Q₁ = 0 := by
    simp only [Q₁, MvPolynomial.aeval_bind₁]
    have hfn : (fun j : Fin parts.length =>
        MvPolynomial.aeval (fun k => (ℓ k : ℂ)) ((E j).toMvPolynomial.map (Int.castRingHom ℚ))) = v :=
      funext hv_eq
    rw [hfn]
    exact hQ0
  have hπrel := (mem_galPermGroup_iff_rel (F := ℚ) (fQ f) ℓ π).1 hπ Q₁ hQ1
  have hQ1' : MvPolynomial.aeval (fun k : Fin f.natDegree => (ℓ (π k) : ℂ)) Q₁ =
      MvPolynomial.aeval (fun i => ((labelOfProd hv hH (σ i) : ℂ))) Q := by
    simp only [Q₁, MvPolynomial.aeval_bind₁]
    have hfn : (fun j : Fin parts.length =>
        MvPolynomial.aeval (fun k => (ℓ (π k) : ℂ))
          ((E j).toMvPolynomial.map (Int.castRingHom ℚ))) = fun j => v (τ j) :=
      funext hv_relabel
    rw [hfn]
    simp only [Q₀, MvPolynomial.aeval_rename]
    congr 1
  rw [← hQ1']
  exact hπrel

theorem lemmaBResolventsP_complete {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) {t : ℕ}
    {O_orb : List (Fin t ↪ Fin f.natDegree)} {parts : List (List (Fin t ↪ Fin f.natDegree))}
    (hsys : IsTupleBlockSystem O_orb parts (GalLab f ℓ)) :
    ((lemmaBResolventsP f a t O_orb parts).run O).isSome = true := by
  have hne := hsys.1
  have hnd := hsys.2.1
  have hsub := hsys.2.2.1
  have hdisj := hsys.2.2.2.1
  obtain ⟨c₀, hc₀_mem, hc₀_inj⟩ := tupleLinear_sep_exists ℓ t O_orb
  obtain ⟨c₁, hc₁_mem, hc₁_inj⟩ := blockSym_sep_exists ℓ O_orb parts hne hnd hsub hdisj c₀ hc₀_inj
  let E : Fin parts.length → SLP f.natDegree := fun i =>
    blockSymSLP f.natDegree t c₀ c₁ (parts.get i)
  have hstab := lemmaBResolventsP_stable ℓ hsys c₀ c₁
  obtain ⟨hnone, -⟩ := labResFastP_spec hO hg parts.length E hstab
  have hne_none : (labResFastP f a parts.length E).run O ≠ none := fun h => absurd (hnone.1 h) (fun nh => nh hc₁_inj)
  cases hrun : (labResFastP f a parts.length E).run O with
  | none => exact absurd hrun hne_none
  | some hb =>
    unfold lemmaBResolventsP
    have hcand : (c₀, c₁) ∈ ((List.range (O_orb.length ^ 2 * t + 1)).map (· + 1)).flatMap
        fun c₀ => ((List.range (parts.length ^ 2 * O_orb.length + 1)).map fun k => ((k + 1 : ℕ) : ℤ)).map
          fun c₁ => (c₀, c₁) :=
      List.mem_flatMap.2 ⟨c₀, hc₀_mem, List.mem_map.2 ⟨c₁, hc₁_mem, rfl⟩⟩
    let body : ℕ × ℤ → GProg (Option (ℕ × ℤ × ℤ[X] × List (ℚ × ℚ))) := fun p => do
      let E' : Fin parts.length → SLP f.natDegree := fun i =>
        blockSymSLP f.natDegree t p.1 p.2 (parts.get i)
      let res ← labResFastP f a parts.length E'
      pure (res.map fun hb => (p.1, p.2, hb.1, hb.2))
    have hbody : (body (c₀, c₁)).run O = some (c₀, c₁, hb.1, hb.2) := by
      dsimp only [body]
      rw [Prog.run_bind]
      change Option.map (fun hb => (c₀, c₁, hb.1, hb.2))
        ((labResFastP f a parts.length E).run O) = some (c₀, c₁, hb.1, hb.2)
      rw [hrun]; rfl
    obtain ⟨out, hout⟩ := firstSomeM_isSome (g := body) hcand hbody
    rw [hout]; rfl

theorem lemmaBResolventsP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) (t : ℕ) :
    ∃ K : ℕ, ∀ f a (O_orb : List (Fin t ↪ Fin f.natDegree))
      (parts : List (List (Fin t ↪ Fin f.natDegree))),
      (lemmaBResolventsP f a t O_orb parts).cost O ≤
        K * (f.natDegree + inSize f a + O_orb.length + parts.length +
          (parts.map List.length).sum + t + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := labResFastP_cost hO hA
  let C₀B : ℕ → ℕ := fun X => X * X * X + 1
  let C₁B : ℕ → ℕ := fun X => X * X * X + 1
  let SB : ℕ → ℕ := fun X => X * (X * (X * C₀B X + 13) + C₁B X + 16) + 4 * X
  let B : ℕ → ℕ := fun X =>
    (C₀B X * C₁B X) * (K₁ * (X + SB X + 2) ^ K₁)
  have hC0 : PolyB C₀B := polyB_add (polyB_mul (polyB_mul polyB_id polyB_id) polyB_id) (polyB_const 1)
  have hC1 : PolyB C₁B := hC0
  have hSB : PolyB SB := polyB_add
    (polyB_mul polyB_id (polyB_add (polyB_add (polyB_mul polyB_id
      (polyB_add (polyB_mul polyB_id hC0) (polyB_const 13))) hC1) (polyB_const 16)))
    (polyB_mul (polyB_const 4) polyB_id)
  have hB : PolyB B := polyB_mul (polyB_mul hC0 hC1)
    (polyB_mul (polyB_const K₁) (polyB_pow (polyB_add (polyB_add polyB_id hSB) (polyB_const 2)) K₁))
  obtain ⟨K, hK⟩ := hB
  refine ⟨K, fun f a O_orb parts => le_trans ?_
    (hK (f.natDegree + inSize f a + O_orb.length + parts.length + (parts.map List.length).sum + t))⟩
  set X := f.natDegree + inSize f a + O_orb.length + parts.length + (parts.map List.length).sum + t
  unfold lemmaBResolventsP
  dsimp only
  let c0s := (List.range (O_orb.length ^ 2 * t + 1)).map (· + 1)
  let c1s := (List.range (parts.length ^ 2 * O_orb.length + 1)).map fun k => ((k + 1 : ℕ) : ℤ)
  let cands := c0s.flatMap fun c₀ => c1s.map fun c₁ => (c₀, c₁)
  have hc0_len : c0s.length ≤ C₀B X := by
    simp only [c0s, List.length_map, List.length_range, C₀B]
    have h1 : O_orb.length ≤ X := by omega
    have h2 : t ≤ X := by omega
    have hsq : O_orb.length ^ 2 * t ≤ X * X * X := by
      rw [sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h2
    omega
  have hc1_len : c1s.length ≤ C₁B X := by
    simp only [c1s, List.length_map, List.length_range, C₁B]
    have h1 : parts.length ≤ X := by omega
    have h2 : O_orb.length ≤ X := by omega
    have hsq : parts.length ^ 2 * O_orb.length ≤ X * X * X := by
      rw [sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h2
    omega
  have hcands_len : cands.length ≤ C₀B X * C₁B X := by
    have hlen : cands.length = c0s.length * c1s.length := by
      dsimp only [cands]
      induction c0s with
      | nil => simp
      | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]
    rw [hlen]
    exact Nat.mul_le_mul hc0_len hc1_len
  refine (cost_firstSomeM_le O _ cands (c := K₁ * (X + SB X + 2) ^ K₁) fun p hp => ?_).trans ?_
  · simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
    have hp' : p.1 ∈ c0s ∧ p.2 ∈ c1s := by
      rcases List.mem_flatMap.1 hp with ⟨c₀, hc0, hp2⟩
      rcases List.mem_map.1 hp2 with ⟨c₁, hc1, rfl⟩
      exact ⟨hc0, hc1⟩
    have hp1_le : p.1 ≤ C₀B X := by
      simp only [c0s, List.mem_map, List.mem_range] at hp'
      obtain ⟨k, hk, hkeq⟩ := hp'.1
      rw [← hkeq]
      have hk' : k + 1 ≤ O_orb.length ^ 2 * t + 1 := by omega
      have h1 : O_orb.length ≤ X := by omega
      have h2 : t ≤ X := by omega
      have hsq : O_orb.length ^ 2 * t ≤ X * X * X := by rw [sq]; exact Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h2
      simp only [C₀B]; omega
    have hp2_le : p.2.natAbs ≤ C₁B X := by
      simp only [c1s, List.mem_map, List.mem_range] at hp'
      obtain ⟨k, hk, hkeq⟩ := hp'.2
      rw [← hkeq]
      have hna : ((k + 1 : ℕ) : ℤ).natAbs = k + 1 := Int.natAbs_natCast (k + 1)
      rw [hna]
      have h1 : parts.length ≤ X := by omega
      have h2 : O_orb.length ≤ X := by omega
      have hsq : parts.length ^ 2 * O_orb.length ≤ X * X * X := by rw [sq]; exact Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h2
      simp only [C₁B]; omega
    have hsum_slp : (∑ i : Fin parts.length, slpMeasure (blockSymSLP f.natDegree t p.1 p.2 (parts.get i))) ≤
        SB X := by
      have hterm : ∀ i : Fin parts.length,
          slpMeasure (blockSymSLP f.natDegree t p.1 p.2 (parts.get i)) ≤
            (parts.get i).length * (X * (X * C₀B X + 13) + C₁B X + 16) + 4 := by
        intro i
        refine (slpMeasure_blockSymSLP_le p.1 p.2 (parts.get i)).trans ?_
        have htX : t ≤ X := by omega
        gcongr
      calc ∑ i : Fin parts.length, slpMeasure (blockSymSLP f.natDegree t p.1 p.2 (parts.get i))
          ≤ ∑ i : Fin parts.length, ((parts.get i).length * (X * (X * C₀B X + 13) + C₁B X + 16) + 4) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = (∑ i : Fin parts.length, (parts.get i).length) * (X * (X * C₀B X + 13) + C₁B X + 16) +
              parts.length * 4 := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_fin, smul_eq_mul]
        _ = (parts.map List.length).sum * (X * (X * C₀B X + 13) + C₁B X + 16) + 4 * parts.length := by
            have hsum_eq : ∑ i : Fin parts.length, (parts.get i).length = (parts.map List.length).sum := by
              rw [sum_univ_eq_sum_finRange]
              change ((List.finRange parts.length).map fun i => (parts.get i).length).sum =
                (parts.map List.length).sum
              congr 1
              exact List.ext_getElem (by simp) fun k hk _ => by simp
            rw [hsum_eq, mul_comm parts.length 4]
        _ ≤ X * (X * (X * C₀B X + 13) + C₁B X + 16) + 4 * X := by
            have h1 : (parts.map List.length).sum ≤ X := by omega
            have h2 : parts.length ≤ X := by omega
            gcongr
    refine (hK₁ f a parts.length (fun i => blockSymSLP f.natDegree t p.1 p.2 (parts.get i))).2.trans ?_
    exact Nat.mul_le_mul_left K₁ (Nat.pow_le_pow_left (by omega) K₁)
  · simp only [B]
    exact Nat.mul_le_mul_right _ hcands_len

end OrbitalLemmaB

/-! ### Computability checks (`#assert_computable`) -/

section ComputabilityChecks

/-- info: GaloisGroups.E2E.Primitive.stepAll is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.stepAll

/-- info: GaloisGroups.E2E.Primitive.stepsLinP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.stepsLinP

/-- info: GaloisGroups.E2E.Primitive.stabChainP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.stabChainP

/-- info: GaloisGroups.E2E.Primitive.memGenP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.memGenP

/-- info: GaloisGroups.E2E.Primitive.isSubgroupGenP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.isSubgroupGenP

/-- info: GaloisGroups.E2E.Primitive.eqGenP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.eqGenP

/-- info: GaloisGroups.E2E.Primitive.isNormalGenP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.isNormalGenP

/-- info: GaloisGroups.E2E.Primitive.normalClosureP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.normalClosureP

/-- info: GaloisGroups.E2E.Primitive.commutatorSubgroupP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.commutatorSubgroupP

/-- info: GaloisGroups.E2E.Primitive.derivedSubgroupP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.derivedSubgroupP

/-- info: GaloisGroups.E2E.Primitive.solvableResidualP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.solvableResidualP

/-- info: GaloisGroups.E2E.Primitive.isSolvableGenP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.isSolvableGenP

/-- info: GaloisGroups.E2E.Primitive.centralizerInListP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.centralizerInListP

/-- info: GaloisGroups.E2E.Primitive.findConjugatorInListP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.findConjugatorInListP

/-- info: GaloisGroups.E2E.Primitive.induceOnBlocksP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.induceOnBlocksP

/-- info: GaloisGroups.E2E.Primitive.multilinearSumSLP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.multilinearSumSLP

/-- info: GaloisGroups.E2E.Primitive.ordered2LinearSumSLP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.ordered2LinearSumSLP

/-- info: GaloisGroups.E2E.Primitive.ordered3LinearSumSLP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.ordered3LinearSumSLP

/-- info: GaloisGroups.E2E.Primitive.ordered4LinearSumSLP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.ordered4LinearSumSLP

/-- info: GaloisGroups.E2E.Primitive.powBinQP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.powBinQP

/-- info: GaloisGroups.E2E.Primitive.gtTwoNegPow is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.gtTwoNegPow

/-- info: GaloisGroups.E2E.Primitive.checkPairSepP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.checkPairSepP

/-- info: GaloisGroups.E2E.Primitive.multilinearSepP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.multilinearSepP

/-- info: GaloisGroups.E2E.Primitive.multilinearSepFamilyP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.multilinearSepFamilyP

/-- info: GaloisGroups.E2E.Primitive.symOrbitalGraphsP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.symOrbitalGraphsP

/-- info: GaloisGroups.E2E.Primitive.cartesianFactorP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.cartesianFactorP

/-- info: GaloisGroups.E2E.Primitive.fhsProductStructureP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.fhsProductStructureP

/-- info: GaloisGroups.E2E.Primitive.stabOrbWrapP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.stabOrbWrapP

/-- info: GaloisGroups.E2E.Primitive.setOrbWrapP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.setOrbWrapP

/-- info: GaloisGroups.E2E.Primitive.tupleOrbBoundedP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.tupleOrbBoundedP

/-- info: GaloisGroups.E2E.Primitive.reachMat is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.reachMat

/-- info: GaloisGroups.E2E.Primitive.fwTable is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.fwTable

/-- info: GaloisGroups.E2E.Primitive.graphComponentsP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.graphComponentsP

/-- info: GaloisGroups.E2E.Primitive.joinPartitionsP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.joinPartitionsP

/-- info: GaloisGroups.E2E.Primitive.tupleOrbitalGraphsP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.tupleOrbitalGraphsP

/-- info: GaloisGroups.E2E.Primitive.blockSymSLP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.blockSymSLP

/-- info: GaloisGroups.E2E.Primitive.lemmaBResolventsP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.lemmaBResolventsP

/-- info: GaloisGroups.E2E.Primitive.pairCheckFastP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.pairCheckFastP

/-- info: GaloisGroups.E2E.Primitive.symPolySLPFastOfApproxP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.symPolySLPFastOfApproxP

/-- info: GaloisGroups.E2E.Primitive.labResFastP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.labResFastP

/-- info: GaloisGroups.E2E.Primitive.closeFastP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.closeFastP

/-- info: GaloisGroups.E2E.Primitive.blockFastP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.blockFastP

/-- info: GaloisGroups.E2E.Primitive.injCheckFastP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.injCheckFastP

/-- info: GaloisGroups.E2E.Primitive.orbitsWithValsFastP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.orbitsWithValsFastP

/-- info: GaloisGroups.E2E.Primitive.tupleOrbFastP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.tupleOrbFastP

end ComputabilityChecks

end GaloisGroups.E2E.Primitive
