import Mathlib
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.RelNF
import GaloisGroups.E2E.Primitive.SymPolyNF
import GaloisGroups.E2E.Primitive.WreathLift.AlgebraicLemmas
import GaloisGroups.E2E.Primitive.WreathLift.GroupHelpers

/-!
# Computable normal-chain refinement (`findMinimalNormalChainP`)

This module implements polynomial-time derived-series and elementary abelian `p`-layer refinement
down to `H^∞`, together with correctness and complexity bounds:

1. `derivedChainAuxP`: derived-series descent to `H^∞`.
2. `peelAbelianPrimeP` & `refineAbelianStepP`: elementary abelian `p`-power peeling across
   primes `p ≤ n`.
3. `findMinimalNormalChainP`: tagged normal chain `(isAbelian, gens)` down to `⊥`.
-/

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open scoped commutatorElement

/-! ## 1. Computable normal-chain refinement (`findMinimalNormalChainP`) -/

section NormalChain

/-- Derived series descent from `cur` down to `H^∞` (`fuel` steps, returning list of
intermediate subgroup generator lists from `cur` down to `H^∞`).

Uncharged local steps: those of `derivedSubgroupP` and `isSubgroupGenP`. -/
def derivedChainAuxP (n : ℕ) : ℕ → List (Perm (Fin n)) → GProg (List (List (Perm (Fin n))))
  | 0, cur => pure [cur]
  | k + 1, cur => do
    let nxt ← derivedSubgroupP n cur
    let same ← isSubgroupGenP n cur nxt
    if same then
      pure [cur]
    else do
      let rest ← derivedChainAuxP n k nxt
      pure (cur :: rest)

/-- Peel elementary abelian `p`-power layers between `top` and `bot` (with `[top, top] ≤ bot`)
for a fixed prime `p`.

Uncharged local steps: powering `g ^ p` per generator (`O(|top| · log p · n)`), charged by
`stepsLinP`, and those of `simsReduceP` and `eqGenP`. -/
def peelAbelianPrimeP (n p : ℕ) : ℕ → List (Perm (Fin n)) → List (Perm (Fin n)) →
    GProg (List (List (Perm (Fin n))))
  | 0, top, _ => pure [top]
  | k + 1, top, bot => do
    stepsLinP ((top.length + 1) * (Nat.size p + 1) * (n + 1) + 1)
    let pGens := top.map fun g => g ^ p
    let mid ← simsReduceP (bot ++ pGens)
    let eqTop ← eqGenP n top mid
    if eqTop then
      pure [top]
    else do
      let eqBot ← eqGenP n mid bot
      if eqBot then
        pure [top, bot]
      else do
        let tail ← peelAbelianPrimeP n p k mid bot
        pure (top :: tail)

/-- Refine one abelian step `top / bot` across all primes `p ≤ n` (`p ≥ 2`).

Uncharged local steps: primality check (`O(n)`), `List.range`, and those of `peelAbelianPrimeP`. -/
def refineAbelianStepP (n : ℕ) (top bot : List (Perm (Fin n))) :
    GProg (List (List (Perm (Fin n)))) := do
  let primes := (List.range (n + 1)).filter fun p => decide (2 ≤ p ∧ p.Prime)
  stepsLinP (n * n + 1)
  let layers ← primes.foldlM (fun acc p => do
    let cur := acc.getLastD top
    let eqB ← eqGenP n cur bot
    if eqB then
      pure acc
    else do
      let seg ← peelAbelianPrimeP n p (n * n + 1) cur bot
      pure (acc.dropLast ++ seg)) [top]
  pure layers

/-- Convert consecutive pairs of subgroups `[L₀, L₁, ..., L_k]` into tagged pairs
`(true, L₀) :: ...` representing quotient layers. -/
def tagAbelianChain {n : ℕ} : List (List (Perm (Fin n))) → List (Bool × List (Perm (Fin n)))
  | [] => []
  | [x] => [(true, x)]
  | x :: xs => (true, x) :: tagAbelianChain xs

/-- Compute a normal chain of `⟨gens⟩`: first an elementary-abelian refined derived series down
to `H^∞` (`true`), followed by `(false, H^∞)` and `(false, [])` if `H^∞ ≠ ⊥`.

Uncharged local steps: those of `simsReduceP`, `derivedChainAuxP`, `refineAbelianStepP`,
and checking triviality of generators (`O(n²)`). -/
def findMinimalNormalChainP (n : ℕ) (gens : List (Perm (Fin n))) :
    GProg (List (Bool × List (Perm (Fin n)))) := do
  let reds ← simsReduceP gens
  let dChain ← derivedChainAuxP n (n * n + 1) reds
  let refined ← (dChain.zip dChain.tail).foldlM
    (fun (acc : List (Bool × List (Perm (Fin n))))
        (pr : List (Perm (Fin n)) × List (Perm (Fin n))) => do
    let seg ← refineAbelianStepP n pr.1 pr.2
    pure (acc ++ (seg.dropLast.map fun s => (true, s)))) []
  let res := dChain.getLastD reds
  stepsLinP (res.length * (n + 1) + 1)
  let isTriv := res.all fun g => (firstMoved g).isNone
  if isTriv then
    pure (refined ++ [(true, [])])
  else
    pure (refined ++ [(false, res), (false, [])])

end NormalChain

/-! ### Computability checks (`#assert_computable`) -/

section ComputabilityChecks

/-- info: GaloisGroups.E2E.Primitive.derivedChainAuxP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.derivedChainAuxP

/-- info: GaloisGroups.E2E.Primitive.peelAbelianPrimeP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.peelAbelianPrimeP

/-- info: GaloisGroups.E2E.Primitive.refineAbelianStepP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.refineAbelianStepP

/-- info: GaloisGroups.E2E.Primitive.findMinimalNormalChainP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.findMinimalNormalChainP

end ComputabilityChecks

/-! ## 2. Correctness and cost theorems -/

section SpecsAndCosts

variable {O : GOracle}

private theorem conj_commutator_mem_of_normal {n : ℕ} {G H : Subgroup (Perm (Fin n))}
    (hH_norm : ∀ a ∈ G, ∀ h ∈ H, a * h * a⁻¹ ∈ H) :
    ∀ a ∈ G, ∀ c ∈ ⁅H, H⁆, a * c * a⁻¹ ∈ ⁅H, H⁆ := by
  intro a ha c hc
  let M : Subgroup (Perm (Fin n)) :=
    { carrier := {x | a * x * a⁻¹ ∈ ⁅H, H⁆}
      one_mem' := by simp
      mul_mem' := fun {x y} hx hy => by
        have heq : a * (x * y) * a⁻¹ = (a * x * a⁻¹) * (a * y * a⁻¹) := by group
        change a * (x * y) * a⁻¹ ∈ ⁅H, H⁆
        rw [heq]
        exact Subgroup.mul_mem _ hx hy
      inv_mem' := fun {x} hx => by
        have heq : a * x⁻¹ * a⁻¹ = (a * x * a⁻¹)⁻¹ := by group
        change a * x⁻¹ * a⁻¹ ∈ ⁅H, H⁆
        rw [heq]
        exact Subgroup.inv_mem _ hx }
  have hle : ⁅H, H⁆ ≤ M := by
    rw [Subgroup.commutator_le]
    intro u hu v hv
    change a * ⁅u, v⁆ * a⁻¹ ∈ ⁅H, H⁆
    have hconj : a * ⁅u, v⁆ * a⁻¹ = ⁅a * u * a⁻¹, a * v * a⁻¹⁆ := by
      simp [commutatorElement_def]
      group
    rw [hconj]
    exact Subgroup.commutator_le.mp le_rfl (a * u * a⁻¹) (hH_norm a ha u hu)
      (a * v * a⁻¹) (hH_norm a ha v hv)
  exact hle hc

private theorem derivedChainAuxP_spec (O : GOracle) (n fuel : ℕ) (gens cur : List (Perm (Fin n)))
    (hle : genGroup cur ≤ genGroup gens)
    (hnorm : ∀ a ∈ genGroup gens, ∀ h ∈ genGroup cur, a * h * a⁻¹ ∈ genGroup cur) :
    let dc := (derivedChainAuxP n fuel cur).run O
    dc ≠ [] ∧
    dc.head? = some cur ∧
    (∀ L ∈ dc, L.length ≤ max cur.length (n * n) ∧ genGroup L ≤ genGroup gens ∧
      ∀ a ∈ genGroup gens, ∀ h ∈ genGroup L, a * h * a⁻¹ ∈ genGroup L) ∧
    (∀ i : ℕ, (hi : i + 1 < dc.length) →
      genGroup (dc[i + 1]'hi) ≤ genGroup (dc[i]'(by omega)) ∧
      genGroup (dc[i + 1]'hi) = ⁅genGroup (dc[i]'(by omega)), genGroup (dc[i]'(by omega))⁆) ∧
    (Nat.card (genGroup cur) < 2 ^ fuel →
      ⁅genGroup (dc.getLastD cur), genGroup (dc.getLastD cur)⁆ = genGroup (dc.getLastD cur)) := by
  induction fuel generalizing cur with
  | zero =>
    intro dc
    dsimp [dc, derivedChainAuxP]
    refine ⟨by simp, rfl, fun L hL => ?_, fun i hi => by simp at hi, fun hlt => ?_⟩
    · simp only [List.mem_singleton] at hL; subst hL
      exact ⟨le_max_left _ _, hle, hnorm⟩
    · have hpos : 0 < Nat.card (genGroup cur) := Nat.card_pos
      simp at hlt; omega
  | succ k ih =>
    intro dc
    dsimp only [dc]
    set nxt := (derivedSubgroupP n cur).run O
    have hnxt_eq : genGroup nxt = ⁅genGroup cur, genGroup cur⁆ :=
      (derivedSubgroupP_spec O n cur).1
    have hnxt_len : nxt.length ≤ n * n := (derivedSubgroupP_spec O n cur).2
    have hnxt_le_cur : genGroup nxt ≤ genGroup cur := by
      rw [hnxt_eq]
      exact Subgroup.commutator_le.2 fun g₁ hg₁ g₂ hg₂ => by
        rw [commutatorElement_def]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hg₁ hg₂)
          (Subgroup.inv_mem _ hg₁)) (Subgroup.inv_mem _ hg₂)
    have hnxt_norm : ∀ a ∈ genGroup gens, ∀ h ∈ genGroup nxt, a * h * a⁻¹ ∈ genGroup nxt := by
      rw [hnxt_eq]
      exact conj_commutator_mem_of_normal hnorm
    by_cases hsame : genGroup cur ≤ genGroup nxt
    · have heq : genGroup nxt = genGroup cur := le_antisymm hnxt_le_cur hsame
      have hdc_branch : dc = [cur] := by
        dsimp only [dc]
        rw [derivedChainAuxP, Prog.run_bind, Prog.run_bind]
        change Prog.run O (if (isSubgroupGenP n cur nxt).run O = true then pure [cur] else
          do let rest ← derivedChainAuxP n k nxt; pure (cur :: rest)) = [cur]
        have htrue : (isSubgroupGenP n cur nxt).run O = true := (isSubgroupGenP_spec O n cur nxt).2 hsame
        simp [htrue, Prog.run_pure']
      have aux : ∀ dc' : List (List (Perm (Fin n))), dc' = [cur] →
          dc' ≠ [] ∧
          dc'.head? = some cur ∧
          (∀ L ∈ dc', L.length ≤ max cur.length (n * n) ∧ genGroup L ≤ genGroup gens ∧
            ∀ a ∈ genGroup gens, ∀ h ∈ genGroup L, a * h * a⁻¹ ∈ genGroup L) ∧
          (∀ i : ℕ, (hi : i + 1 < dc'.length) →
            genGroup (dc'[i + 1]'hi) ≤ genGroup (dc'[i]'(by omega)) ∧
            genGroup (dc'[i + 1]'hi) = ⁅genGroup (dc'[i]'(by omega)), genGroup (dc'[i]'(by omega))⁆) ∧
          (Nat.card (genGroup cur) < 2 ^ (k + 1) →
            ⁅genGroup (dc'.getLastD cur), genGroup (dc'.getLastD cur)⁆ = genGroup (dc'.getLastD cur)) := by
        rintro dc' rfl
        refine ⟨by simp, rfl, fun L hL => ?_, fun i hi => by simp at hi, fun _ => ?_⟩
        · simp only [List.mem_singleton] at hL; subst hL
          exact ⟨le_max_left _ _, hle, hnorm⟩
        · simpa [List.getLastD, ← hnxt_eq] using heq
      exact aux dc hdc_branch
    · have hdc_branch : dc = cur :: (derivedChainAuxP n k nxt).run O := by
        dsimp only [dc]
        rw [derivedChainAuxP, Prog.run_bind, Prog.run_bind]
        change (if (isSubgroupGenP n cur nxt).run O = true then pure [cur] else
          do let rest ← derivedChainAuxP n k nxt; pure (cur :: rest)).run O =
          cur :: (derivedChainAuxP n k nxt).run O
        have hfalse : (isSubgroupGenP n cur nxt).run O = false := by
          cases hb : (isSubgroupGenP n cur nxt).run O
          · rfl
          · exact absurd ((isSubgroupGenP_spec O n cur nxt).1 hb) hsame
        simp [hfalse]
      have hcard_lt : Nat.card (genGroup nxt) < Nat.card (genGroup cur) := by
        have hfin : Finite (genGroup cur) := Subtype.finite
        have hfin_nxt : Finite (genGroup nxt) := Subtype.finite
        have hidx : (genGroup nxt).subgroupOf (genGroup cur) ≠ ⊤ := by
          intro htop
          apply hsame
          intro x hx
          have : (⟨x, hx⟩ : genGroup cur) ∈ (genGroup nxt).subgroupOf (genGroup cur) := htop ▸ Subgroup.mem_top _
          exact this
        have hmul := Subgroup.card_mul_index ((genGroup nxt).subgroupOf (genGroup cur))
        have hcard_sub : Nat.card ((genGroup nxt).subgroupOf (genGroup cur)) = Nat.card (genGroup nxt) := by
          refine Nat.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, hnxt_le_cur x.2⟩, x.2⟩,
            fun _ => rfl, fun _ => rfl⟩
        rw [hcard_sub] at hmul
        have hcur_pos : 0 < Nat.card (genGroup cur) := Nat.card_pos
        have hnxt_pos : 0 < Nat.card (genGroup nxt) := Nat.card_pos
        have hidx_ne0 : ((genGroup nxt).subgroupOf (genGroup cur)).index ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hmul; omega
        have hidx_gt1 : 1 < ((genGroup nxt).subgroupOf (genGroup cur)).index := by
          by_contra hle1
          have h1 : ((genGroup nxt).subgroupOf (genGroup cur)).index = 1 := by omega
          exact hidx (Subgroup.index_eq_one.1 h1)
        nlinarith
      have hrec := ih nxt (hnxt_le_cur.trans hle) hnxt_norm
      obtain ⟨hne, hhead, hmem, hstep, hlast⟩ := hrec
      set rest := (derivedChainAuxP n k nxt).run O
      have aux : ∀ dc' : List (List (Perm (Fin n))), dc' = cur :: rest →
          dc' ≠ [] ∧
          dc'.head? = some cur ∧
          (∀ L ∈ dc', L.length ≤ max cur.length (n * n) ∧ genGroup L ≤ genGroup gens ∧
            ∀ a ∈ genGroup gens, ∀ h ∈ genGroup L, a * h * a⁻¹ ∈ genGroup L) ∧
          (∀ i : ℕ, (hi : i + 1 < dc'.length) →
            genGroup (dc'[i + 1]'hi) ≤ genGroup (dc'[i]'(by omega)) ∧
            genGroup (dc'[i + 1]'hi) = ⁅genGroup (dc'[i]'(by omega)), genGroup (dc'[i]'(by omega))⁆) ∧
          (Nat.card (genGroup cur) < 2 ^ (k + 1) →
            ⁅genGroup (dc'.getLastD cur), genGroup (dc'.getLastD cur)⁆ = genGroup (dc'.getLastD cur)) := by
        rintro dc' rfl
        refine ⟨by simp, rfl, ?_, ?_, ?_⟩
        · intro L hL
          rcases List.mem_cons.1 hL with rfl | hL
          · exact ⟨le_max_left _ _, hle, hnorm⟩
          · obtain ⟨hl, hg, hn⟩ := hmem L hL
            refine ⟨hl.trans ?_, hg, hn⟩
            simp [hnxt_len]
        · intro i hi
          cases i with
          | zero =>
            have hrest_cons : ∃ as, rest = nxt :: as := by
              cases hrest : rest with
              | nil => exact absurd hrest hne
              | cons a as =>
                rw [hrest] at hhead
                injection hhead with h1
                exact ⟨as, h1 ▸ rfl⟩
            obtain ⟨as, has⟩ := hrest_cons
            simp only [List.getElem_cons_succ, List.getElem_cons_zero, has]
            exact ⟨hnxt_le_cur, hnxt_eq⟩
          | succ j =>
            simp only [List.length_cons] at hi
            exact hstep j (by dsimp only [rest] at hi; omega)
        · intro hlt
          have hlt_nxt : Nat.card (genGroup nxt) < 2 ^ k := by
            have : 2 * Nat.card (genGroup nxt) ≤ Nat.card (genGroup cur) := by
              have hfin_cur : Finite (genGroup cur) := Subtype.finite
              have hmul := Subgroup.card_mul_index ((genGroup nxt).subgroupOf (genGroup cur))
              have hcur_pos : 0 < Nat.card (genGroup cur) := Nat.card_pos
              have hidx_ne0 : ((genGroup nxt).subgroupOf (genGroup cur)).index ≠ 0 := by
                intro h0; rw [h0, mul_zero] at hmul; omega
              have hidx_ge2 : 2 ≤ ((genGroup nxt).subgroupOf (genGroup cur)).index := by
                by_contra hlt2
                have h1 : ((genGroup nxt).subgroupOf (genGroup cur)).index = 1 := by omega
                exact (show ((genGroup nxt).subgroupOf (genGroup cur)) ≠ ⊤ from fun htop => hsame fun x hx =>
                  (by have : (⟨x, hx⟩ : genGroup cur) ∈ (genGroup nxt).subgroupOf (genGroup cur) := htop ▸ Subgroup.mem_top _; exact this)) (Subgroup.index_eq_one.1 h1)
              have hcard_sub : Nat.card ((genGroup nxt).subgroupOf (genGroup cur)) = Nat.card (genGroup nxt) :=
                Nat.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, hnxt_le_cur x.2⟩, x.2⟩,
                  fun _ => rfl, fun _ => rfl⟩
              rw [hcard_sub] at hmul
              nlinarith
            rw [pow_succ] at hlt
            omega
          have hgetLast : (cur :: rest).getLastD cur = rest.getLastD nxt := by
            cases hrest : rest with
            | nil => exact absurd hrest hne
            | cons a as =>
              have ha : a = nxt := by rw [hrest] at hhead; injection hhead
              subst ha
              simp [List.getLastD]
          rw [hgetLast]
          exact hlast hlt_nxt
      exact aux dc hdc_branch

private theorem derivedChainAuxP_cost {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n fuel : ℕ) (gens : List (Perm (Fin n))),
      (derivedChainAuxP n fuel gens).cost O ≤
        K * (fuel + 1) * (n + gens.length + 2) ^ K := by
  obtain ⟨Kd, hKd⟩ := cost_derivedSubgroupP hO
  obtain ⟨Ks, hKs⟩ := cost_isSubgroupGenP hO
  refine ⟨2 * max Kd Ks * 3 ^ max Kd Ks + 2 * max Kd Ks + 2, fun n fuel => ?_⟩
  set C := max Kd Ks
  have hc_step : ∀ (cur : List (Perm (Fin n))),
      (derivedSubgroupP n cur).cost O +
        (isSubgroupGenP n cur ((derivedSubgroupP n cur).run O)).cost O ≤
      2 * C * (n + cur.length + n * n + 2) ^ C := by
    intro cur
    have h1 := hKd n cur
    have hlen : ((derivedSubgroupP n cur).run O).length ≤ n * n := (derivedSubgroupP_spec O n cur).2
    have h2 := hKs n cur ((derivedSubgroupP n cur).run O)
    have hpow1 : (n + cur.length + 2) ^ Kd ≤ (n + cur.length + n * n + 2) ^ C :=
      (Nat.pow_le_pow_left (by omega) Kd).trans
        (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    have hpow2 : (n + cur.length + ((derivedSubgroupP n cur).run O).length + 2) ^ Ks ≤
        (n + cur.length + n * n + 2) ^ C :=
      (Nat.pow_le_pow_left (by omega) Ks).trans
        (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    have hC1 : Kd ≤ C := le_max_left _ _
    have hC2 : Ks ≤ C := le_max_right _ _
    calc _ ≤ Kd * (n + cur.length + 2) ^ Kd +
            Ks * (n + cur.length + ((derivedSubgroupP n cur).run O).length + 2) ^ Ks := Nat.add_le_add h1 h2
      _ ≤ C * (n + cur.length + n * n + 2) ^ C + C * (n + cur.length + n * n + 2) ^ C := by gcongr
      _ = 2 * C * (n + cur.length + n * n + 2) ^ C := by ring
  have hgen : ∀ f gens, (derivedChainAuxP n f gens).cost O ≤
      f * (2 * C * (n + max gens.length (n * n) + n * n + 2) ^ C) := by
    intro f
    induction f with
    | zero => intro gens; simp [derivedChainAuxP]
    | succ k ih =>
      intro gens
      dsimp only [derivedChainAuxP]
      simp only [Prog.cost_bind]
      set nxt := (derivedSubgroupP n gens).run O
      have hnxt_len : nxt.length ≤ n * n := (derivedSubgroupP_spec O n gens).2
      have hc := hc_step gens
      have hc' : (derivedSubgroupP n gens).cost O +
          (isSubgroupGenP n gens nxt).cost O ≤
          2 * C * (n + max gens.length (n * n) + n * n + 2) ^ C :=
        hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      have htail : (if (isSubgroupGenP n gens nxt).run O = true then
            (pure [gens] : GProg (List (List (Perm (Fin n)))))
          else (do
            let rest ← derivedChainAuxP n k nxt
            pure (gens :: rest))).cost O ≤
          k * (2 * C * (n + max gens.length (n * n) + n * n + 2) ^ C) := by
        split_ifs
        · simp
        · simp only [Prog.cost_bind]
          have hp0 : (pure (gens :: (derivedChainAuxP n k nxt).run O) :
              GProg (List (List (Perm (Fin n))))).cost O = 0 := by simp
          rw [hp0, add_zero]
          refine (ih nxt).trans ?_
          have hm : max nxt.length (n * n) ≤ max gens.length (n * n) := by omega
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      have hsum := Nat.add_le_add hc' htail
      dsimp only [nxt] at hsum ⊢
      calc (derivedSubgroupP n gens).cost O +
            ((isSubgroupGenP n gens ((derivedSubgroupP n gens).run O)).cost O +
              (if (isSubgroupGenP n gens ((derivedSubgroupP n gens).run O)).run O = true then
                (pure [gens] : GProg (List (List (Perm (Fin n)))))
              else (do
                let rest ← derivedChainAuxP n k ((derivedSubgroupP n gens).run O)
                pure (gens :: rest))).cost O)
          = ((derivedSubgroupP n gens).cost O +
              (isSubgroupGenP n gens ((derivedSubgroupP n gens).run O)).cost O) +
              (if (isSubgroupGenP n gens ((derivedSubgroupP n gens).run O)).run O = true then
                (pure [gens] : GProg (List (List (Perm (Fin n)))))
              else (do
                let rest ← derivedChainAuxP n k ((derivedSubgroupP n gens).run O)
                pure (gens :: rest))).cost O := by ring
        _ ≤ 2 * C * (n + max gens.length (n * n) + n * n + 2) ^ C +
              k * (2 * C * (n + max gens.length (n * n) + n * n + 2) ^ C) := hsum
        _ = (k + 1) * (2 * C * (n + max gens.length (n * n) + n * n + 2) ^ C) := by ring
  intro gens
  set N := n + gens.length + 2
  have hN1 : 1 ≤ N := by omega
  have hmax : n + max gens.length (n * n) + n * n + 2 ≤ 3 * N ^ 2 := by
    have hn : n ≤ N := by omega
    have hg : gens.length ≤ N := by omega
    have hnn : n * n ≤ N * N := Nat.mul_le_mul hn hn
    have hmx : max gens.length (n * n) ≤ N * N := by
      have : gens.length ≤ N * N := hg.trans (Nat.le_mul_of_pos_right _ hN1)
      omega
    have hN2 : N * N = N ^ 2 := by ring
    have hN2_ge : 2 ≤ N := by omega
    have hn2 : n + 2 ≤ N * N := by
      calc n + 2 ≤ N := by omega
        _ ≤ N * 2 := Nat.le_mul_of_pos_right N (by omega)
        _ ≤ N * N := Nat.mul_le_mul_left N hN2_ge
    rw [← hN2]
    omega
  have hpow : (n + max gens.length (n * n) + n * n + 2) ^ C ≤ 3 ^ C * N ^ (2 * C) := by
    calc _ ≤ (3 * N ^ 2) ^ C := Nat.pow_le_pow_left hmax C
      _ = 3 ^ C * (N ^ 2) ^ C := mul_pow _ _ _
      _ = 3 ^ C * N ^ (2 * C) := by rw [pow_mul]
  set K := 2 * C * 3 ^ C + 2 * C + 2
  have hK1 : 2 * C ≤ K := by omega
  have hK2 : 2 * C * 3 ^ C ≤ K := by omega
  calc _ ≤ fuel * (2 * C * (n + max gens.length (n * n) + n * n + 2) ^ C) := hgen fuel gens
    _ ≤ (fuel + 1) * (2 * C * (3 ^ C * N ^ (2 * C))) := by
        gcongr
        omega
    _ = (2 * C * 3 ^ C) * (fuel + 1) * N ^ (2 * C) := by ring
    _ ≤ K * (fuel + 1) * N ^ K := by
        have hp := Nat.pow_le_pow_right hN1 hK1
        gcongr

theorem peelAbelianPrime_pow_sub {n p : ℕ} (topGens botGens : List (Perm (Fin n)))
    (hcomm : ⁅genGroup topGens, genGroup topGens⁆ ≤ genGroup botGens) :
    ∀ u ∈ genGroup topGens,
      u ^ p ∈ genGroup (botGens ++ topGens.map fun g => g ^ p) := by
  set T := genGroup topGens
  set M := genGroup (botGens ++ topGens.map fun g => g ^ p)
  have hbotM : genGroup botGens ≤ M := by
    rw [genGroup_le_iff]
    intro g hg
    exact mem_genGroup_of_mem (List.mem_append_left _ hg)
  have hcomm_M : ⁅T, T⁆ ≤ M := hcomm.trans hbotM
  have hnormT : ∀ a ∈ T, ∀ c ∈ ⁅T, T⁆, a * c * a⁻¹ ∈ ⁅T, T⁆ :=
    conj_commutator_mem_of_normal (fun a ha h hh => T.mul_mem (T.mul_mem ha hh) (T.inv_mem ha))
  have hcomm_pow : ∀ x ∈ T, ∀ y ∈ T, ∀ k : ℕ,
      (x * y) ^ k * (x ^ k * y ^ k)⁻¹ ∈ ⁅T, T⁆ := by
    intro x hx y hy k
    induction k with
    | zero => simp
    | succ k ih =>
      have hxy : x * y ∈ T := T.mul_mem hx hy
      have h1 : (x * y) * ((x * y) ^ k * (x ^ k * y ^ k)⁻¹) * (x * y)⁻¹ ∈ ⁅T, T⁆ :=
        hnormT (x * y) hxy _ ih
      have hc2 : y * x ^ k * y⁻¹ * (x ^ k)⁻¹ ∈ ⁅T, T⁆ :=
        Subgroup.commutator_le.mp le_rfl y hy (x ^ k) (T.pow_mem hx k)
      have h2 : x * (y * x ^ k * y⁻¹ * (x ^ k)⁻¹) * x⁻¹ ∈ ⁅T, T⁆ :=
        hnormT x hx _ hc2
      have hid : ((x * y) * ((x * y) ^ k * (x ^ k * y ^ k)⁻¹) * (x * y)⁻¹) *
          (x * (y * x ^ k * y⁻¹ * (x ^ k)⁻¹) * x⁻¹) =
          (x * y) ^ (k + 1) * (x ^ (k + 1) * y ^ (k + 1))⁻¹ := by
        rw [pow_succ', pow_succ', pow_succ]
        group
      rw [← hid]
      exact Subgroup.mul_mem _ h1 h2
  intro u hu
  dsimp only [T] at hu
  unfold genGroup at hu
  induction hu using Subgroup.closure_induction with
  | mem g hg => exact mem_genGroup_of_mem (List.mem_append_right _ (List.mem_map_of_mem hg))
  | one => simp
  | mul x y hx hy hxp hyp =>
    have hc : (x * y) ^ p * (x ^ p * y ^ p)⁻¹ ∈ M :=
      hcomm_M (hcomm_pow x hx y hy p)
    have hmul : (x * y) ^ p = ((x * y) ^ p * (x ^ p * y ^ p)⁻¹) * (x ^ p * y ^ p) := by group
    rw [hmul]
    exact M.mul_mem hc (M.mul_mem hxp hyp)
  | inv x _ hxp =>
    rw [inv_pow]
    exact M.inv_mem hxp

private theorem peelAbelianPrimeP_spec (O : GOracle) {n p : ℕ} (gens : List (Perm (Fin n))) :
    ∀ fuel (topGens botGens : List (Perm (Fin n))),
      genGroup topGens ≤ genGroup gens →
      genGroup botGens ≤ genGroup topGens →
      ⁅genGroup topGens, genGroup topGens⁆ ≤ genGroup botGens →
      (∀ a ∈ genGroup gens, ∀ h ∈ genGroup topGens, a * h * a⁻¹ ∈ genGroup topGens) →
      (∀ a ∈ genGroup gens, ∀ h ∈ genGroup botGens, a * h * a⁻¹ ∈ genGroup botGens) →
      let seg := (peelAbelianPrimeP n p fuel topGens botGens).run O
      seg ≠ [] ∧
      seg.head? = some topGens ∧
      (∀ L ∈ seg, L.length ≤ max topGens.length (max botGens.length (n * n)) ∧
        genGroup botGens ≤ genGroup L ∧ genGroup L ≤ genGroup topGens ∧
        ∀ a ∈ genGroup gens, ∀ h ∈ genGroup L, a * h * a⁻¹ ∈ genGroup L) ∧
      (∀ i : ℕ, (hi : i + 1 < seg.length) →
        genGroup (seg[i + 1]'hi) ≤ genGroup (seg[i]'(by omega)) ∧
        ⁅genGroup (seg[i]'(by omega)), genGroup (seg[i]'(by omega))⁆ ≤ genGroup (seg[i + 1]'hi) ∧
        ∀ u ∈ genGroup (seg[i]'(by omega)), u ^ p ∈ genGroup (seg[i + 1]'hi)) ∧
      ((∀ g ∈ genGroup topGens, ∃ m, p ∣ m → False) ∨ True) := by
  intro fuel
  induction fuel with
  | zero =>
    intro topGens botGens htg hbt hcomm hnt hnb seg
    dsimp [seg, peelAbelianPrimeP]
    refine ⟨by simp, rfl, fun L hL => ?_, fun i hi => by simp at hi, Or.inr trivial⟩
    simp only [List.mem_singleton] at hL; subst hL
    exact ⟨le_max_left _ _, hbt, le_rfl, hnt⟩
  | succ k ih =>
    intro topGens botGens htg hbt hcomm hnt hnb seg
    dsimp only [seg]
    set pGens := topGens.map fun g => g ^ p
    set mid := tableGens (sims [] (botGens ++ pGens))
    have hmid_eq : genGroup mid = genGroup (botGens ++ pGens) := by
      simpa [run_simsReduceP] using (simsReduceP_spec O (botGens ++ pGens)).1
    have hmid_len : mid.length ≤ n * n := by
      simpa [run_simsReduceP] using (simsReduceP_spec O (botGens ++ pGens)).2
    have hbot_mid : genGroup botGens ≤ genGroup mid := by
      rw [hmid_eq, genGroup_le_iff]
      intro g hg
      exact mem_genGroup_of_mem (List.mem_append_left _ hg)
    have hmid_top : genGroup mid ≤ genGroup topGens := by
      rw [hmid_eq, genGroup_le_iff]
      intro g hg
      rcases List.mem_append.1 hg with hb | hp
      · exact hbt (mem_genGroup_of_mem hb)
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
        exact (genGroup topGens).pow_mem (mem_genGroup_of_mem ht) p
    have hpow_mid : ∀ u ∈ genGroup topGens, u ^ p ∈ genGroup mid := by
      rw [hmid_eq]
      exact peelAbelianPrime_pow_sub topGens botGens hcomm
    have hmid_norm : ∀ a ∈ genGroup gens, ∀ h ∈ genGroup mid, a * h * a⁻¹ ∈ genGroup mid := by
      intro a ha h hh
      rw [hmid_eq] at hh ⊢
      unfold genGroup at hh
      induction hh using Subgroup.closure_induction with
      | mem g hg =>
        rcases List.mem_append.1 hg with hb | hp
        · rw [← hmid_eq]
          exact hbot_mid (hnb a ha g (mem_genGroup_of_mem hb))
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
          have hconj : a * t ^ p * a⁻¹ = (a * t * a⁻¹) ^ p := conj_pow a t p
          rw [hconj, ← hmid_eq]
          exact hpow_mid (a * t * a⁻¹) (hnt a ha t (mem_genGroup_of_mem ht))
      | one => simp
      | mul x y _ _ hx hy =>
        have heq : a * (x * y) * a⁻¹ = (a * x * a⁻¹) * (a * y * a⁻¹) := by group
        rw [heq]; exact Subgroup.mul_mem _ hx hy
      | inv x _ hx =>
        have heq : a * x⁻¹ * a⁻¹ = (a * x * a⁻¹)⁻¹ := by group
        rw [heq]; exact Subgroup.inv_mem _ hx
    have hmid_comm : ⁅genGroup mid, genGroup mid⁆ ≤ genGroup botGens :=
      (Subgroup.commutator_mono hmid_top hmid_top).trans hcomm
    by_cases htop_eq : genGroup topGens = genGroup mid
    · have hseg_branch : seg = [topGens] := by
        dsimp only [seg]
        rw [peelAbelianPrimeP, Prog.run_bind, Prog.run_bind]
        simp only [run_simsReduceP]
        change (do
          let eqTop ← eqGenP n topGens mid
          if eqTop = true then pure [topGens]
          else do
            let eqBot ← eqGenP n mid botGens
            if eqBot = true then pure [topGens, botGens]
            else do
              let tail ← peelAbelianPrimeP n p k mid botGens
              pure (topGens :: tail)).run O = [topGens]
        have heqT : (eqGenP n topGens mid).run O = true := (eqGenP_spec O n topGens mid).2 htop_eq
        rw [Prog.run_bind]
        simp [heqT, Prog.run_pure']
      have aux : ∀ seg' : List (List (Perm (Fin n))), seg' = [topGens] →
          seg' ≠ [] ∧
          seg'.head? = some topGens ∧
          (∀ L ∈ seg', L.length ≤ max topGens.length (max botGens.length (n * n)) ∧
            genGroup botGens ≤ genGroup L ∧ genGroup L ≤ genGroup topGens ∧
            ∀ a ∈ genGroup gens, ∀ h ∈ genGroup L, a * h * a⁻¹ ∈ genGroup L) ∧
          (∀ i : ℕ, (hi : i + 1 < seg'.length) →
            genGroup (seg'[i + 1]'hi) ≤ genGroup (seg'[i]'(by omega)) ∧
            ⁅genGroup (seg'[i]'(by omega)), genGroup (seg'[i]'(by omega))⁆ ≤ genGroup (seg'[i + 1]'hi) ∧
            ∀ u ∈ genGroup (seg'[i]'(by omega)), u ^ p ∈ genGroup (seg'[i + 1]'hi)) ∧
          ((∀ g ∈ genGroup topGens, ∃ m, p ∣ m → False) ∨ True) := by
        rintro seg' rfl
        refine ⟨by simp, rfl, fun L hL => ?_, fun i hi => by simp at hi, Or.inr trivial⟩
        simp only [List.mem_singleton] at hL; subst hL
        exact ⟨le_max_left _ _, hbt, le_rfl, hnt⟩
      exact aux seg hseg_branch
    · by_cases hbot_eq : genGroup mid = genGroup botGens
      · have hseg_branch : seg = [topGens, botGens] := by
          dsimp only [seg]
          rw [peelAbelianPrimeP, Prog.run_bind, Prog.run_bind]
          simp only [run_simsReduceP]
          change (do
            let eqTop ← eqGenP n topGens mid
            if eqTop = true then pure [topGens]
            else do
              let eqBot ← eqGenP n mid botGens
              if eqBot = true then pure [topGens, botGens]
              else do
                let tail ← peelAbelianPrimeP n p k mid botGens
                pure (topGens :: tail)).run O = [topGens, botGens]
          have heqT : (eqGenP n topGens mid).run O = false := by
            cases hb : (eqGenP n topGens mid).run O
            · rfl
            · exact absurd ((eqGenP_spec O n topGens mid).1 hb) htop_eq
          have heqB : (eqGenP n mid botGens).run O = true := (eqGenP_spec O n mid botGens).2 hbot_eq
          rw [Prog.run_bind]
          simp [heqT, Prog.run_bind, heqB]
        have aux : ∀ seg' : List (List (Perm (Fin n))), seg' = [topGens, botGens] →
            seg' ≠ [] ∧
            seg'.head? = some topGens ∧
            (∀ L ∈ seg', L.length ≤ max topGens.length (max botGens.length (n * n)) ∧
              genGroup botGens ≤ genGroup L ∧ genGroup L ≤ genGroup topGens ∧
              ∀ a ∈ genGroup gens, ∀ h ∈ genGroup L, a * h * a⁻¹ ∈ genGroup L) ∧
            (∀ i : ℕ, (hi : i + 1 < seg'.length) →
              genGroup (seg'[i + 1]'hi) ≤ genGroup (seg'[i]'(by omega)) ∧
              ⁅genGroup (seg'[i]'(by omega)), genGroup (seg'[i]'(by omega))⁆ ≤ genGroup (seg'[i + 1]'hi) ∧
              ∀ u ∈ genGroup (seg'[i]'(by omega)), u ^ p ∈ genGroup (seg'[i + 1]'hi)) ∧
            ((∀ g ∈ genGroup topGens, ∃ m, p ∣ m → False) ∨ True) := by
          rintro seg' rfl
          refine ⟨by simp, rfl, ?_, ?_, Or.inr trivial⟩
          · intro L hL
            rcases List.mem_cons.1 hL with rfl | hL
            · exact ⟨le_max_left _ _, hbt, le_rfl, hnt⟩
            · simp only [List.mem_singleton] at hL; subst hL
              exact ⟨le_trans (le_max_left _ _) (le_max_right _ _), le_rfl, hbt, hnb⟩
          · intro i hi
            simp only [List.length_cons, List.length_nil] at hi
            have hi0 : i = 0 := by omega
            subst hi0
            exact ⟨hbt, hcomm, fun u hu => hbot_eq ▸ hpow_mid u hu⟩
        exact aux seg hseg_branch
      · have hseg_branch : seg = topGens :: (peelAbelianPrimeP n p k mid botGens).run O := by
          dsimp only [seg]
          rw [peelAbelianPrimeP, Prog.run_bind, Prog.run_bind]
          simp only [run_simsReduceP]
          change (do
            let eqTop ← eqGenP n topGens mid
            if eqTop = true then pure [topGens]
            else do
              let eqBot ← eqGenP n mid botGens
              if eqBot = true then pure [topGens, botGens]
              else do
                let tail ← peelAbelianPrimeP n p k mid botGens
                pure (topGens :: tail)).run O = _
          have heqT : (eqGenP n topGens mid).run O = false := by
            cases hb : (eqGenP n topGens mid).run O
            · rfl
            · exact absurd ((eqGenP_spec O n topGens mid).1 hb) htop_eq
          have heqB : (eqGenP n mid botGens).run O = false := by
            cases hb : (eqGenP n mid botGens).run O
            · rfl
            · exact absurd ((eqGenP_spec O n mid botGens).1 hb) hbot_eq
          rw [Prog.run_bind]
          simp [heqT, Prog.run_bind, heqB]
        have hrec := ih mid botGens (hmid_top.trans htg) hbot_mid hmid_comm hmid_norm hnb
        obtain ⟨hne, hhead, hmem, hstep, _⟩ := hrec
        set tail := (peelAbelianPrimeP n p k mid botGens).run O
        have aux : ∀ seg' : List (List (Perm (Fin n))), seg' = topGens :: tail →
            seg' ≠ [] ∧
            seg'.head? = some topGens ∧
            (∀ L ∈ seg', L.length ≤ max topGens.length (max botGens.length (n * n)) ∧
              genGroup botGens ≤ genGroup L ∧ genGroup L ≤ genGroup topGens ∧
              ∀ a ∈ genGroup gens, ∀ h ∈ genGroup L, a * h * a⁻¹ ∈ genGroup L) ∧
            (∀ i : ℕ, (hi : i + 1 < seg'.length) →
              genGroup (seg'[i + 1]'hi) ≤ genGroup (seg'[i]'(by omega)) ∧
              ⁅genGroup (seg'[i]'(by omega)), genGroup (seg'[i]'(by omega))⁆ ≤ genGroup (seg'[i + 1]'hi) ∧
              ∀ u ∈ genGroup (seg'[i]'(by omega)), u ^ p ∈ genGroup (seg'[i + 1]'hi)) ∧
            ((∀ g ∈ genGroup topGens, ∃ m, p ∣ m → False) ∨ True) := by
          rintro seg' rfl
          refine ⟨by simp, rfl, ?_, ?_, Or.inr trivial⟩
          · intro L hL
            rcases List.mem_cons.1 hL with rfl | hL
            · exact ⟨le_max_left _ _, hbt, le_rfl, hnt⟩
            · obtain ⟨hl, hb, ht, hn⟩ := hmem L hL
              refine ⟨hl.trans ?_, hb, ht.trans hmid_top, hn⟩
              omega
          · intro i hi
            cases i with
            | zero =>
              have htail_cons : ∃ as, tail = mid :: as := by
                cases htail : tail with
                | nil => exact absurd htail hne
                | cons a as =>
                  rw [htail] at hhead
                  injection hhead with h1
                  exact ⟨as, h1 ▸ rfl⟩
              obtain ⟨as, has⟩ := htail_cons
              simp only [List.getElem_cons_succ, List.getElem_cons_zero, has]
              exact ⟨hmid_top, hcomm.trans hbot_mid, hpow_mid⟩
            | succ j =>
              simp only [List.length_cons] at hi
              exact hstep j (by dsimp only [tail] at hi; omega)
        exact aux seg hseg_branch

private theorem peelAbelianPrimeP_cost {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n p fuel : ℕ) (topGens botGens : List (Perm (Fin n))),
      (peelAbelianPrimeP n p fuel topGens botGens).cost O ≤
        K * (fuel + 1) * (n + topGens.length + botGens.length + Nat.size p + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hstep := hK₀ (.prim .step)
  obtain ⟨Ks, hKs⟩ := cost_simsReduceP hO
  obtain ⟨Ke, hKe⟩ := cost_eqGenP hO
  set C := max Ks Ke + K₀ * 3 ^ K₀ + 2
  have hKsC : Ks ≤ C := by omega
  have hKeC : Ke ≤ C := by omega
  have hc : O.cost (.prim .step) ≤ C := hstep.trans (Nat.le_add_right _ _ |>.trans' (Nat.le_add_left _ _))
  have hC2 : 2 ≤ C := by omega
  refine ⟨4 * C * 4 ^ (3 * C) + 6 * C + 4, fun n p fuel => ?_⟩
  have hstep_cost : ∀ (topGens botGens : List (Perm (Fin n))),
      (stepsLinP ((topGens.length + 1) * (Nat.size p + 1) * (n + 1) + 1)).cost O +
      (simsReduceP (botGens ++ topGens.map fun g => g ^ p)).cost O +
      (eqGenP n topGens ((simsReduceP (botGens ++ topGens.map fun g => g ^ p)).run O)).cost O +
      (eqGenP n ((simsReduceP (botGens ++ topGens.map fun g => g ^ p)).run O) botGens).cost O ≤
      4 * C * (n + max topGens.length (n * n) + botGens.length + n * n + Nat.size p + 2) ^ (3 * C) := by
    intro topGens botGens
    set M := n + max topGens.length (n * n) + botGens.length + n * n + Nat.size p + 2
    have hM1 : 1 ≤ M := by omega
    have h1 : (stepsLinP ((topGens.length + 1) * (Nat.size p + 1) * (n + 1) + 1)).cost O ≤
        M ^ 3 * C := by
      refine (cost_stepsLinP_le O _).trans ?_
      have hle : (topGens.length + 1) * (Nat.size p + 1) * (n + 1) + 1 ≤ M ^ 3 := by
        have h1' : topGens.length + 1 ≤ M := by omega
        have h2' : Nat.size p + 1 ≤ M := by omega
        have h3' : n + 1 ≤ M - 1 := by omega
        have hM2 : 1 ≤ M ^ 2 := Nat.one_le_pow 2 M hM1
        calc (topGens.length + 1) * (Nat.size p + 1) * (n + 1) + 1
            ≤ M * M * (M - 1) + 1 := by gcongr
          _ = M ^ 2 * (M - 1) + 1 := by ring
          _ ≤ M ^ 2 * (M - 1) + M ^ 2 := Nat.add_le_add_left hM2 _
          _ = M ^ 2 * (M - 1 + 1) := by ring
          _ = M ^ 3 := by rw [Nat.sub_add_cancel hM1]; ring
      exact Nat.mul_le_mul hle hc
    set mid := (simsReduceP (botGens ++ topGens.map fun g => g ^ p)).run O
    have hmid_len : mid.length ≤ n * n :=
      (simsReduceP_spec O (botGens ++ topGens.map fun g => g ^ p)).2
    have h2 : (simsReduceP (botGens ++ topGens.map fun g => g ^ p)).cost O ≤ C * M ^ C := by
      refine (hKs n _).trans ?_
      have hlen : n + (botGens ++ topGens.map fun g => g ^ p).length + 2 ≤ M := by
        simp; omega
      exact Nat.mul_le_mul hKsC ((Nat.pow_le_pow_left hlen Ks).trans (Nat.pow_le_pow_right hM1 hKsC))
    have h3 : (eqGenP n topGens mid).cost O ≤ C * M ^ C := by
      refine (hKe n topGens mid).trans ?_
      have hlen : n + topGens.length + mid.length + 2 ≤ M := by omega
      exact Nat.mul_le_mul hKeC ((Nat.pow_le_pow_left hlen Ke).trans (Nat.pow_le_pow_right hM1 hKeC))
    have h4 : (eqGenP n mid botGens).cost O ≤ C * M ^ C := by
      refine (hKe n mid botGens).trans ?_
      have hlen : n + mid.length + botGens.length + 2 ≤ M := by omega
      exact Nat.mul_le_mul hKeC ((Nat.pow_le_pow_left hlen Ke).trans (Nat.pow_le_pow_right hM1 hKeC))
    have h3C : 3 ≤ 3 * C := by omega
    have hC3C : C ≤ 3 * C := by omega
    have hp3 : M ^ 3 ≤ M ^ (3 * C) := Nat.pow_le_pow_right hM1 h3C
    have hpC : M ^ C ≤ M ^ (3 * C) := Nat.pow_le_pow_right hM1 hC3C
    have h1' : M ^ 3 * C ≤ C * M ^ (3 * C) := by
      rw [Nat.mul_comm (M ^ 3) C]; exact Nat.mul_le_mul_left C hp3
    have h2' : C * M ^ C ≤ C * M ^ (3 * C) := Nat.mul_le_mul_left C hpC
    have h12 : (stepsLinP ((topGens.length + 1) * (Nat.size p + 1) * (n + 1) + 1)).cost O +
        (simsReduceP (botGens ++ topGens.map fun g => g ^ p)).cost O ≤
        C * M ^ (3 * C) + C * M ^ (3 * C) :=
      Nat.add_le_add (h1.trans h1') (h2.trans h2')
    have h34 : (eqGenP n topGens mid).cost O + (eqGenP n mid botGens).cost O ≤
        C * M ^ (3 * C) + C * M ^ (3 * C) :=
      Nat.add_le_add (h3.trans h2') (h4.trans h2')
    have hsum1234 : (stepsLinP ((topGens.length + 1) * (Nat.size p + 1) * (n + 1) + 1)).cost O +
        (simsReduceP (botGens ++ topGens.map fun g => g ^ p)).cost O +
        (eqGenP n topGens mid).cost O + (eqGenP n mid botGens).cost O ≤
        (C * M ^ (3 * C) + C * M ^ (3 * C)) + (C * M ^ (3 * C) + C * M ^ (3 * C)) := by
      simpa only [Nat.add_assoc] using Nat.add_le_add h12 h34
    refine hsum1234.trans_eq ?_
    generalize (M ^ (3 * C)) = M3C
    ring
  have hgen : ∀ f topGens botGens,
      (peelAbelianPrimeP n p f topGens botGens).cost O ≤
        f * (4 * C * (n + max topGens.length (n * n) + botGens.length + n * n + Nat.size p + 2) ^ (3 * C)) := by
    intro f
    induction f with
    | zero => intro t b; simp [peelAbelianPrimeP]
    | succ k ih =>
      intro t b
      dsimp only [peelAbelianPrimeP]
      simp only [Prog.cost_bind, apply_ite (Prog.cost O)]
      set mid := (simsReduceP (b ++ t.map fun g => g ^ p)).run O
      have hmid_len : mid.length ≤ n * n :=
        (simsReduceP_spec O (b ++ t.map fun g => g ^ p)).2
      have hc' : (stepsLinP ((t.length + 1) * (Nat.size p + 1) * (n + 1) + 1)).cost O +
          (simsReduceP (b ++ t.map fun g => g ^ p)).cost O +
          (eqGenP n t mid).cost O +
          (eqGenP n mid b).cost O ≤
          4 * C * (n + max t.length (n * n) + b.length + n * n + Nat.size p + 2) ^ (3 * C) :=
        hstep_cost t b
      have htail : (if (eqGenP n t mid).run O = true then (pure [t] : GProg _).cost O
          else (eqGenP n mid b).cost O +
            (if (eqGenP n mid b).run O = true then (pure [t, b] : GProg _).cost O
            else (peelAbelianPrimeP n p k mid b).cost O +
              (pure (t :: (peelAbelianPrimeP n p k mid b).run O) : GProg _).cost O)) ≤
          (eqGenP n mid b).cost O +
            k * (4 * C * (n + max t.length (n * n) + b.length + n * n + Nat.size p + 2) ^ (3 * C)) := by
        split_ifs
        · simp
        · simp
        · have hp0 : (pure (t :: (peelAbelianPrimeP n p k mid b).run O) : GProg _).cost O = 0 := by simp
          rw [hp0, add_zero]
          have hrec := ih mid b
          have hm : max mid.length (n * n) ≤ max t.length (n * n) := by omega
          have hpow := Nat.pow_le_pow_left (by omega : n + max mid.length (n * n) + b.length + n * n + Nat.size p + 2 ≤
            n + max t.length (n * n) + b.length + n * n + Nat.size p + 2) (3 * C)
          have hsub : (peelAbelianPrimeP n p k mid b).cost O ≤
              k * (4 * C * (n + max t.length (n * n) + b.length + n * n + Nat.size p + 2) ^ (3 * C)) :=
            hrec.trans (Nat.mul_le_mul_left k (Nat.mul_le_mul_left (4 * C) hpow))
          exact Nat.add_le_add_left hsub _
      have htmp := Nat.add_le_add_left htail
        ((stepsLinP ((t.length + 1) * (Nat.size p + 1) * (n + 1) + 1)).cost O +
          ((simsReduceP (b ++ t.map fun g => g ^ p)).cost O + (eqGenP n t mid).cost O))
      have hsum3 : (stepsLinP ((t.length + 1) * (Nat.size p + 1) * (n + 1) + 1)).cost O +
          ((simsReduceP (b ++ t.map fun g => g ^ p)).cost O +
          ((eqGenP n t mid).cost O +
            (if (eqGenP n t mid).run O = true then (pure [t] : GProg _).cost O
            else (eqGenP n mid b).cost O +
              (if (eqGenP n mid b).run O = true then (pure [t, b] : GProg _).cost O
              else (peelAbelianPrimeP n p k mid b).cost O +
                (pure (t :: (peelAbelianPrimeP n p k mid b).run O) : GProg _).cost O)))) ≤
          ((stepsLinP ((t.length + 1) * (Nat.size p + 1) * (n + 1) + 1)).cost O +
            (simsReduceP (b ++ t.map fun g => g ^ p)).cost O +
            (eqGenP n t mid).cost O + (eqGenP n mid b).cost O) +
            k * (4 * C * (n + max t.length (n * n) + b.length + n * n + Nat.size p + 2) ^ (3 * C)) := by
        simpa only [← Nat.add_assoc] using htmp
      refine hsum3.trans ((Nat.add_le_add_right hc' _).trans_eq ?_)
      generalize (4 * C * (n + max t.length (n * n) + b.length + n * n + Nat.size p + 2) ^ (3 * C)) = B
      ring
  intro topGens botGens
  set N := n + topGens.length + botGens.length + Nat.size p + 2
  have hN1 : 1 ≤ N := by omega
  have hmax : n + max topGens.length (n * n) + botGens.length + n * n + Nat.size p + 2 ≤ 4 * N ^ 2 := by
    have hn : n ≤ N := by omega
    have hnn : n * n ≤ N ^ 2 := by
      have : n * n ≤ N * N := Nat.mul_le_mul hn hn
      calc n * n ≤ N * N := this
        _ = N ^ 2 := by ring
    have htop : topGens.length ≤ N ^ 2 := by
      have h1 : topGens.length ≤ N := by omega
      have h2 : N ≤ N ^ 2 := Nat.le_self_pow (by omega) N
      exact h1.trans h2
    have hleN2 : N ≤ N ^ 2 := Nat.le_self_pow (by omega) N
    omega
  have hpow : (n + max topGens.length (n * n) + botGens.length + n * n + Nat.size p + 2) ^ (3 * C) ≤
      4 ^ (3 * C) * N ^ (6 * C) := by
    have hexp : 2 * (3 * C) = 6 * C := by ring
    calc _ ≤ (4 * N ^ 2) ^ (3 * C) := Nat.pow_le_pow_left hmax (3 * C)
      _ = 4 ^ (3 * C) * (N ^ 2) ^ (3 * C) := mul_pow _ _ _
      _ = 4 ^ (3 * C) * N ^ (6 * C) := by rw [← pow_mul, hexp]
  set K := 4 * C * 4 ^ (3 * C) + 6 * C + 4
  have hK1 : 6 * C ≤ K := by omega
  have hK2 : 4 * C * 4 ^ (3 * C) ≤ K := by omega
  have hstep1 := (hgen fuel topGens botGens).trans
    (Nat.mul_le_mul (Nat.le_succ fuel) (Nat.mul_le_mul_left (4 * C) hpow))
  have hstep2 : (fuel + 1) * (4 * C * (4 ^ (3 * C) * N ^ (6 * C))) =
      (4 * C * 4 ^ (3 * C)) * (fuel + 1) * N ^ (6 * C) := by
    generalize (4 ^ (3 * C)) = F4
    generalize (N ^ (6 * C)) = N6
    ring
  have hp := Nat.pow_le_pow_right hN1 hK1
  exact (hstep1.trans_eq hstep2).trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ hK2) hp)

theorem findMinimalNormalChainP_spec (O : GOracle) (n : ℕ) (gens : List (Perm (Fin n))) :
    let chain := (findMinimalNormalChainP n gens).run O
    chain ≠ [] ∧
    (∀ e ∈ chain, e.2.length ≤ max gens.length (n * n) ∧
      genGroup e.2 ≤ genGroup gens ∧
      ∀ a ∈ genGroup gens, ∀ h ∈ genGroup e.2, a * h * a⁻¹ ∈ genGroup e.2) ∧
    (chain.getLastD (true, [])).2 = [] := by
  intro chain
  simp only [chain, findMinimalNormalChainP, Prog.run_bind, run_simsReduceP]
  set reds := tableGens (sims [] gens)
  have hreds_eq : genGroup reds = genGroup gens := by
    simpa [run_simsReduceP] using (simsReduceP_spec O gens).1
  have hreds_len : reds.length ≤ n * n := by
    simpa [run_simsReduceP] using (simsReduceP_spec O gens).2
  have hd := derivedChainAuxP_spec O n (n * n + 1) gens reds (le_of_eq hreds_eq)
    (fun a ha h hh => by rw [← hreds_eq] at ha; exact (genGroup reds).mul_mem ((genGroup reds).mul_mem ha hh) ((genGroup reds).inv_mem ha))
  obtain ⟨hd_ne, hd_head, hd_mem, hd_step, hd_last⟩ := hd
  set dChain := (derivedChainAuxP n (n * n + 1) reds).run O
  have href : ∀ (pairs : List (List (Perm (Fin n)) × List (Perm (Fin n))))
      (init : List (Bool × List (Perm (Fin n)))),
      (∀ e ∈ init, e.2.length ≤ max gens.length (n * n) ∧
        genGroup e.2 ≤ genGroup gens ∧
        ∀ a ∈ genGroup gens, ∀ h ∈ genGroup e.2, a * h * a⁻¹ ∈ genGroup e.2) →
      (∀ pr ∈ pairs,
        pr.1.length ≤ max gens.length (n * n) ∧ pr.2.length ≤ max gens.length (n * n) ∧
        genGroup pr.1 ≤ genGroup gens ∧ genGroup pr.2 ≤ genGroup pr.1 ∧
        ⁅genGroup pr.1, genGroup pr.1⁆ ≤ genGroup pr.2 ∧
        (∀ a ∈ genGroup gens, ∀ h ∈ genGroup pr.1, a * h * a⁻¹ ∈ genGroup pr.1) ∧
        (∀ a ∈ genGroup gens, ∀ h ∈ genGroup pr.2, a * h * a⁻¹ ∈ genGroup pr.2)) →
      ∀ e ∈ (pairs.foldlM
          (fun (acc : List (Bool × List (Perm (Fin n))))
              (pr : List (Perm (Fin n)) × List (Perm (Fin n))) => do
          let seg ← refineAbelianStepP n pr.1 pr.2
          pure (acc ++ (seg.dropLast.map fun s => (true, s)))) init).run O,
        e.2.length ≤ max gens.length (n * n) ∧
        genGroup e.2 ≤ genGroup gens ∧
        ∀ a ∈ genGroup gens, ∀ h ∈ genGroup e.2, a * h * a⁻¹ ∈ genGroup e.2 := by
    intro pairs
    induction pairs with
    | nil => intro init hinit _; simpa [Prog.run_pure'] using hinit
    | cons pr ps ih =>
      intro init hinit hpairs
      simp only [List.foldlM_cons, Prog.run_bind]
      have hpr := hpairs pr List.mem_cons_self
      refine ih _ ?_ (fun q hq => hpairs q (List.mem_cons_of_mem _ hq))
      intro e he
      simp only [Prog.run_pure', List.mem_append, List.mem_map] at he
      rcases he with he | ⟨s, hs, rfl⟩
      · exact hinit e he
      · have hseg : ∀ (ps : List ℕ) (acc : List (List (Perm (Fin n)))),
            acc ≠ [] →
            (∀ L ∈ acc, L.length ≤ max gens.length (n * n) ∧
              genGroup pr.2 ≤ genGroup L ∧ genGroup L ≤ genGroup pr.1 ∧
              ∀ a ∈ genGroup gens, ∀ h ∈ genGroup L, a * h * a⁻¹ ∈ genGroup L) →
            ∀ L ∈ (ps.foldlM
                (fun (acc : List (List (Perm (Fin n)))) (p : ℕ) => do
                let cur := acc.getLastD pr.1
                let eqB ← eqGenP n cur pr.2
                if eqB then pure acc
                else do
                  let seg ← peelAbelianPrimeP n p (n * n + 1) cur pr.2
                  pure (acc.dropLast ++ seg)) acc).run O,
              L.length ≤ max gens.length (n * n) ∧
              genGroup pr.2 ≤ genGroup L ∧ genGroup L ≤ genGroup pr.1 ∧
              ∀ a ∈ genGroup gens, ∀ h ∈ genGroup L, a * h * a⁻¹ ∈ genGroup L := by
          intro ps
          induction ps with
          | nil => intro acc _ hacc; simpa [Prog.run_pure'] using hacc
          | cons p ps ihp =>
            intro acc hacc_ne hacc
            simp only [List.foldlM_cons, Prog.run_bind]
            refine ihp _ ?_ ?_
            · split_ifs
              · exact hacc_ne
              · simp only [Prog.run_bind, Prog.run_pure', ne_eq, List.append_eq_nil_iff, not_and]
                intro _
                exact (peelAbelianPrimeP_spec O (p := p) gens (n * n + 1) (acc.getLastD pr.1) pr.2
                  ((hacc _ (getLastD_mem_of_ne_nil hacc_ne)).2.2.1.trans hpr.2.2.1)
                  (hacc _ (getLastD_mem_of_ne_nil hacc_ne)).2.1
                  ((Subgroup.commutator_mono (hacc _ (getLastD_mem_of_ne_nil hacc_ne)).2.2.1
                    (hacc _ (getLastD_mem_of_ne_nil hacc_ne)).2.2.1).trans hpr.2.2.2.2.1)
                  (hacc _ (getLastD_mem_of_ne_nil hacc_ne)).2.2.2 hpr.2.2.2.2.2.2).1
            · split_ifs
              · simpa [Prog.run_pure'] using hacc
              · intro L hL
                simp only [Prog.run_bind, Prog.run_pure', List.mem_append] at hL
                rcases hL with hL | hL
                · exact hacc L (List.dropLast_subset _ hL)
                · have hpeel := peelAbelianPrimeP_spec O (p := p) gens (n * n + 1)
                    (acc.getLastD pr.1) pr.2
                    ((hacc _ (getLastD_mem_of_ne_nil hacc_ne)).2.2.1.trans hpr.2.2.1)
                    (hacc _ (getLastD_mem_of_ne_nil hacc_ne)).2.1
                    ((Subgroup.commutator_mono (hacc _ (getLastD_mem_of_ne_nil hacc_ne)).2.2.1
                      (hacc _ (getLastD_mem_of_ne_nil hacc_ne)).2.2.1).trans hpr.2.2.2.2.1)
                    (hacc _ (getLastD_mem_of_ne_nil hacc_ne)).2.2.2 hpr.2.2.2.2.2.2
                  obtain ⟨hl, hb, ht, hn⟩ := hpeel.2.2.1 L hL
                  have hcur := hacc (acc.getLastD pr.1) (getLastD_mem_of_ne_nil hacc_ne)
                  refine ⟨hl.trans (by omega), hb, ht.trans hcur.2.2.1, hn⟩
        have hs' := List.mem_of_mem_dropLast hs
        simp only [refineAbelianStepP, Prog.run_bind] at hs'
        have hres := hseg _ [pr.1] (by simp) (fun L hL => by
          simp only [List.mem_singleton] at hL; subst hL
          exact ⟨hpr.1, hpr.2.2.2.1, le_rfl, hpr.2.2.2.2.2.1⟩) s hs'
        exact ⟨hres.1, hres.2.2.1.trans hpr.2.2.1, hres.2.2.2⟩
  have hpairs_ok : ∀ pr ∈ dChain.zip dChain.tail,
      pr.1.length ≤ max gens.length (n * n) ∧ pr.2.length ≤ max gens.length (n * n) ∧
      genGroup pr.1 ≤ genGroup gens ∧ genGroup pr.2 ≤ genGroup pr.1 ∧
      ⁅genGroup pr.1, genGroup pr.1⁆ ≤ genGroup pr.2 ∧
      (∀ a ∈ genGroup gens, ∀ h ∈ genGroup pr.1, a * h * a⁻¹ ∈ genGroup pr.1) ∧
      (∀ a ∈ genGroup gens, ∀ h ∈ genGroup pr.2, a * h * a⁻¹ ∈ genGroup pr.2) := by
    intro pr hpr
    obtain ⟨i, hi1, hi2, hget⟩ := mem_zip_iff_getElem.1 hpr
    have hpos : 0 < dChain.length := List.length_pos_of_ne_nil hd_ne
    have hi_tail : i < dChain.length - 1 := by simpa [List.length_tail] using hi2
    have hi_succ : i + 1 < dChain.length := by omega
    have hpr1 : pr.1 = dChain[i] := by rw [← hget]
    have hpr2 : pr.2 = dChain[i + 1]'hi_succ := by
      have ht : dChain.tail[i] = dChain[i + 1]'hi_succ := List.getElem_tail (by simpa [List.length_tail] using hi2)
      rw [← hget]; exact ht
    rw [hpr1, hpr2]
    have hm1 := hd_mem dChain[i] (List.getElem_mem _)
    have hm2 := hd_mem (dChain[i + 1]'hi_succ) (List.getElem_mem _)
    have hs := hd_step i hi_succ
    exact ⟨hm1.1.trans (by omega), hm2.1.trans (by omega), hm1.2.1, hs.1, hs.2.symm.le, hm1.2.2, hm2.2.2⟩
  have href_ok := href (dChain.zip dChain.tail) [] (fun _ h => by cases h) hpairs_ok
  set res := dChain.getLastD reds
  have hres_mem : res ∈ dChain := getLastD_mem_of_ne_nil hd_ne
  have hres_ok := hd_mem res hres_mem
  split_ifs
  · refine ⟨by simp, ?_, by simp⟩
    intro e he
    simp only [Prog.run_pure', List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with he | rfl
    · exact href_ok e he
    · have hnil_bot : genGroup ([] : List (Perm (Fin n))) ≤ genGroup gens := by
        rw [genGroup_nil_eq_bot]; exact bot_le
      exact ⟨by simp, hnil_bot, fun a _ h hh => by
        rw [genGroup_nil_eq_bot, Subgroup.mem_bot] at hh; subst hh; simp⟩
  · refine ⟨by simp, ?_, by simp⟩
    intro e he
    simp only [Prog.run_pure', List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with he | rfl | rfl
    · exact href_ok e he
    · exact ⟨hres_ok.1.trans (by omega), hres_ok.2.1, hres_ok.2.2⟩
    · have hnil_bot : genGroup ([] : List (Perm (Fin n))) ≤ genGroup gens := by
        rw [genGroup_nil_eq_bot]; exact bot_le
      exact ⟨by simp, hnil_bot, fun a _ h hh => by
        rw [genGroup_nil_eq_bot, Subgroup.mem_bot] at hh; subst hh; simp⟩

private theorem refineAbelianStepP_cost {O : GOracle} (_hO : Level0Spec O)
    (C : ℕ) (hKp : ∃ Kp : ℕ, Kp ≤ C ∧ ∀ n p f topGens botGens,
      (peelAbelianPrimeP n p f topGens botGens).cost O ≤
        Kp * (f + 1) * (n + topGens.length + botGens.length + Nat.size p + 2) ^ Kp)
    (hKe : ∃ Ke : ℕ, Ke ≤ C ∧ ∀ n (a b : List (Perm (Fin n))),
      (eqGenP n a b).cost O ≤ Ke * (n + a.length + b.length + 2) ^ Ke)
    (hstepC : O.cost (.prim .step) ≤ C)
    (n : ℕ) (gens top bot : List (Perm (Fin n)))
    (htop : top.length ≤ max gens.length (n * n))
    (hbot : bot.length ≤ max gens.length (n * n)) :
    (refineAbelianStepP n top bot).cost O ≤
      (n + 1) * (3 * C * (n * n + 2) *
        (n + max gens.length (n * n) + max gens.length (n * n) + n + 2) ^ C + C * (n * n + 1)) := by
  obtain ⟨Kp, hKpC, hKp⟩ := hKp
  obtain ⟨Ke, hKeC, hKe⟩ := hKe
  set primes := (List.range (n + 1)).filter fun p => decide (2 ≤ p ∧ p.Prime)
  have hprimes_len : primes.length ≤ n + 1 := (List.length_filter_le _ _).trans (by simp)
  have hprimes_le : ∀ p ∈ primes, Nat.size p ≤ n := fun p hp => by
    simp only [primes, List.mem_filter, List.mem_range, decide_eq_true_eq] at hp
    have : Nat.size p ≤ p := nat_size_le_self p
    omega
  set N := n + max gens.length (n * n) + max gens.length (n * n) + n + 2
  have hN1 : 1 ≤ N := by omega
  have hc1 : (stepsLinP (n * n + 1)).cost O ≤ (n * n + 1) * C :=
    (cost_stepsLinP_le O _).trans (Nat.mul_le_mul_left _ hstepC)
  have hfn2 : ∀ (acc : List (List (Perm (Fin n))))
      (_ : ∀ L ∈ acc, L.length ≤ max gens.length (n * n)) (p : ℕ),
      p ∈ primes →
      (do
        let cur := acc.getLastD top
        let eqB ← eqGenP n cur bot
        if eqB then pure acc
        else do
          let seg ← peelAbelianPrimeP n p (n * n + 1) cur bot
          pure (acc.dropLast ++ seg)).cost O ≤
        2 * C * (n * n + 2) * N ^ C := by
    intro acc hacc p hp
    have hcur_len : (acc.getLastD top).length ≤ max gens.length (n * n) := by
      cases acc with
      | nil => exact htop
      | cons x xs => exact hacc _ (getLastD_mem_of_ne_nil (by simp))
    have hp_sz := hprimes_le p hp
    simp only [Prog.cost_bind, apply_ite (Prog.cost O)]
    have h1 : (eqGenP n (acc.getLastD top) bot).cost O ≤ C * N ^ C := by
      refine (hKe n _ bot).trans ?_
      exact Nat.mul_le_mul hKeC ((Nat.pow_le_pow_left (by omega) Ke).trans (Nat.pow_le_pow_right hN1 hKeC))
    have h2 : (if (eqGenP n (acc.getLastD top) bot).run O = true then
          (pure acc : GProg (List (List (Perm (Fin n))))).cost O
        else
          (peelAbelianPrimeP n p (n * n + 1) (acc.getLastD top) bot).cost O +
          (pure (acc.dropLast ++ (peelAbelianPrimeP n p (n * n + 1) (acc.getLastD top) bot).run O) :
            GProg (List (List (Perm (Fin n))))).cost O) ≤ C * (n * n + 2) * N ^ C := by
      split_ifs
      · simp
      · have hp0 : (pure (acc.dropLast ++ (peelAbelianPrimeP n p (n * n + 1) (acc.getLastD top) bot).run O) :
            GProg (List (List (Perm (Fin n))))).cost O = 0 := by simp
        rw [hp0, add_zero]
        refine (hKp n p (n * n + 1) _ bot).trans ?_
        have hpow : (n + (acc.getLastD top).length + bot.length + Nat.size p + 2) ^ Kp ≤ N ^ C :=
          (Nat.pow_le_pow_left (by omega) Kp).trans (Nat.pow_le_pow_right hN1 hKpC)
        exact Nat.mul_le_mul (Nat.mul_le_mul hKpC le_rfl) hpow
    have hn2 : 1 ≤ n * n + 2 := by omega
    have h1' : C * N ^ C ≤ C * (n * n + 2) * N ^ C := by
      have hmul := Nat.mul_le_mul_right (N ^ C) (Nat.mul_le_mul_left C hn2)
      simpa [mul_assoc] using hmul
    have hstep : C * N ^ C + C * (n * n + 2) * N ^ C ≤ 2 * C * (n * n + 2) * N ^ C := by
      have hsum := Nat.add_le_add_right h1' (C * (n * n + 2) * N ^ C)
      refine hsum.trans_eq ?_
      generalize (N ^ C) = NC
      ring
    exact (Nat.add_le_add h1 h2).trans hstep
  have hfold : (primes.foldlM (fun (acc : List (List (Perm (Fin n)))) (p : ℕ) => do
        let cur := acc.getLastD top
        let eqB ← eqGenP n cur bot
        if eqB then pure acc
        else do
          let seg ← peelAbelianPrimeP n p (n * n + 1) cur bot
          pure (acc.dropLast ++ seg)) [top]).cost O ≤
      primes.length * (2 * C * (n * n + 2) * N ^ C) := by
    exact cost_foldlM_le_inv O
      (c := 2 * C * (n * n + 2) * N ^ C)
      (fun acc => ∀ L ∈ acc, L.length ≤ max gens.length (n * n))
      (fun (acc : List (List (Perm (Fin n)))) (p : ℕ) => do
        let cur := acc.getLastD top
        let eqB ← eqGenP n cur bot
        if eqB then pure acc
        else do
          let seg ← peelAbelianPrimeP n p (n * n + 1) cur bot
          pure (acc.dropLast ++ seg))
      primes [top] (fun L hL => by simp only [List.mem_singleton] at hL; subst hL; exact htop)
      (fun acc hacc p _ => by
        simp only [Prog.run_bind]
        split_ifs
        · simpa [Prog.run_pure'] using hacc
        · intro L hL
          simp only [Prog.run_bind, Prog.run_pure', List.mem_append] at hL
          rcases hL with hL | hL
          · exact hacc L (List.dropLast_subset _ hL)
          · have hpeel_len : ∀ f (a b : List (Perm (Fin n))),
                ∀ M ∈ (peelAbelianPrimeP n p f a b).run O, M.length ≤ max a.length (max b.length (n * n)) := by
              intro f
              induction f with
              | zero => intro a b M hM; simp [peelAbelianPrimeP] at hM; subst hM; exact le_max_left _ _
              | succ k ihk =>
                intro a b M hM
                dsimp only [peelAbelianPrimeP] at hM
                simp only [Prog.run_bind, run_simsReduceP] at hM
                set mid := tableGens (sims [] (b ++ a.map fun g => g ^ p))
                have hmid_len : mid.length ≤ n * n := by
                  simpa [mid, run_simsReduceP] using (simsReduceP_spec O (b ++ a.map fun g => g ^ p)).2
                split_ifs at hM
                · simp only [Prog.run_pure', List.mem_singleton] at hM; subst hM; exact le_max_left _ _
                · simp only [Prog.run_bind] at hM
                  split_ifs at hM
                  · simp only [Prog.run_pure', List.mem_cons, List.mem_nil_iff, or_false] at hM
                    rcases hM with rfl | rfl
                    · exact le_max_left _ _
                    · exact le_trans (le_max_left _ _) (le_max_right _ _)
                  · simp only [Prog.run_bind, Prog.run_pure', List.mem_cons] at hM
                    rcases hM with rfl | hM
                    · exact le_max_left _ _
                    · exact (ihk mid b M hM).trans (by omega)
            have hcur_len : (acc.getLastD top).length ≤ max gens.length (n * n) := by
              cases acc with
              | nil => exact htop
              | cons x xs => exact hacc _ (getLastD_mem_of_ne_nil (by simp))
            exact (hpeel_len _ _ _ L hL).trans (by omega))
      hfn2
  have hbind : (refineAbelianStepP n top bot).cost O ≤
      (n * n + 1) * C + (primes.length * (2 * C * (n * n + 2) * N ^ C) + 0) := by
    simp only [refineAbelianStepP, Prog.cost_bind]
    exact Nat.add_le_add hc1 (Nat.add_le_add_right hfold 0)
  have h1' : (n * n + 1) * C ≤ (n + 1) * (C * (n * n + 1)) := by
    have hmul := Nat.mul_le_mul_right (C * (n * n + 1)) (by omega : 1 ≤ n + 1)
    have heq1 : (n * n + 1) * C = 1 * (C * (n * n + 1)) := by ring
    exact heq1 ▸ hmul
  have h2' : primes.length * (2 * C * (n * n + 2) * N ^ C) ≤
      (n + 1) * (3 * C * (n * n + 2) * N ^ C) := by
    have hr : 2 * C * (n * n + 2) * N ^ C ≤ 3 * C * (n * n + 2) * N ^ C := by
      have hmul := Nat.mul_le_mul_right ((n * n + 2) * N ^ C) (Nat.mul_le_mul_right C (by omega : 2 ≤ 3))
      simpa [Nat.mul_assoc] using hmul
    exact Nat.mul_le_mul hprimes_len hr
  have hsum : (n * n + 1) * C + (primes.length * (2 * C * (n * n + 2) * N ^ C) + 0) ≤
      (n + 1) * (3 * C * (n * n + 2) * N ^ C + C * (n * n + 1)) := by
    have hadd := Nat.add_le_add h1' h2'
    have hdist : (n + 1) * (C * (n * n + 1)) + (n + 1) * (3 * C * (n * n + 2) * N ^ C) =
        (n + 1) * (3 * C * (n * n + 2) * N ^ C + C * (n * n + 1)) := by
      generalize (C * (n * n + 1)) = A
      generalize (3 * C * (n * n + 2) * N ^ C) = B
      ring
    omega
  exact hbind.trans hsum

theorem cost_findMinimalNormalChainP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) (gens : List (Perm (Fin n))),
      (findMinimalNormalChainP n gens).cost O ≤ K * (n + gens.length + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hstep := hK₀ (.prim .step)
  obtain ⟨Ks, hKs⟩ := cost_simsReduceP hO
  obtain ⟨Kd, hKd⟩ := derivedChainAuxP_cost hO
  obtain ⟨Kp, hKp⟩ := peelAbelianPrimeP_cost hO
  obtain ⟨Ke, hKe⟩ := cost_eqGenP hO
  obtain ⟨C, hKsC, hKdC, hKpC, hKeC, hstepC⟩ :
      ∃ C : ℕ, Ks ≤ C ∧ Kd ≤ C ∧ Kp ≤ C ∧ Ke ≤ C ∧ O.cost (.prim .step) ≤ C := by
    refine ⟨max (max Ks Kd) (max Kp Ke) + K₀ * 3 ^ K₀ + 2, ?_, ?_, ?_, ?_, ?_⟩
    · exact ((le_max_left Ks Kd).trans ((le_max_left _ _).trans (Nat.le_add_right _ _))).trans (Nat.le_add_right _ _)
    · exact ((le_max_right Ks Kd).trans ((le_max_left _ _).trans (Nat.le_add_right _ _))).trans (Nat.le_add_right _ _)
    · exact ((le_max_left Kp Ke).trans ((le_max_right _ _).trans (Nat.le_add_right _ _))).trans (Nat.le_add_right _ _)
    · exact ((le_max_right Kp Ke).trans ((le_max_right _ _).trans (Nat.le_add_right _ _))).trans (Nat.le_add_right _ _)
    · exact hstep.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have href_cost : ∀ (n : ℕ) (gens top bot : List (Perm (Fin n))),
      top.length ≤ max gens.length (n * n) → bot.length ≤ max gens.length (n * n) →
      (refineAbelianStepP n top bot).cost O ≤
        (n + 1) * (3 * C * (n * n + 2) * (n + max gens.length (n * n) + max gens.length (n * n) + n + 2) ^ C + C * (n * n + 1)) :=
    refineAbelianStepP_cost hO C ⟨Kp, hKpC, hKp⟩ ⟨Ke, hKeC, hKe⟩ hstepC
  refine ⟨12 * C * 5 ^ C + 4 * C + 8, fun n gens => ?_⟩
  set reds := tableGens (sims [] gens)
  have hreds_len : reds.length ≤ n * n := by
    simpa [reds, run_simsReduceP] using (simsReduceP_spec O gens).2
  set dChain := (derivedChainAuxP n (n * n + 1) reds).run O
  have hd_spec := derivedChainAuxP_spec O n (n * n + 1) gens reds
    (by simpa [reds, run_simsReduceP] using (simsReduceP_spec O gens).1.le)
    (fun a ha h hh => by
      have heq := (simsReduceP_spec O gens).1
      rw [run_simsReduceP] at heq
      rw [← heq] at ha
      exact (genGroup reds).mul_mem ((genGroup reds).mul_mem ha hh) ((genGroup reds).inv_mem ha))
  have hd_len : dChain.length ≤ n * n + 2 := by
    have hlen_aux : ∀ f (cur : List (Perm (Fin n))),
        ((derivedChainAuxP n f cur).run O).length ≤ f + 1 := by
      intro f
      induction f with
      | zero => intro cur; simp [derivedChainAuxP]
      | succ k ih =>
        intro cur
        dsimp only [derivedChainAuxP]
        simp only [Prog.run_bind]
        split_ifs
        · simp [Prog.run_pure']
        · simp only [Prog.run_bind, Prog.run_pure', List.length_cons]
          exact Nat.succ_le_succ (ih _)
    exact hlen_aux (n * n + 1) reds
  set N := n + gens.length + 2
  have hN1 : 1 ≤ N := by omega
  have hnn2 : (n + 2) * (n + 2) ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
  have hN2_eq : N * N = N ^ 2 := (sq N).symm
  have hN2_pos : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN1
  have h1 : (simsReduceP gens).cost O ≤ C * N ^ C :=
    (hKs n gens).trans (Nat.mul_le_mul hKsC (Nat.pow_le_pow_right hN1 hKsC))
  have h2 : (derivedChainAuxP n (n * n + 1) reds).cost O ≤ C * (n * n + 2) * (N ^ 2) ^ C := by
    refine (hKd n (n * n + 1) reds).trans ?_
    have hredsN : n + reds.length + 2 ≤ N ^ 2 :=
      (by nlinarith : n + reds.length + 2 ≤ (n + 2) * (n + 2)).trans (hnn2.trans_eq hN2_eq)
    have hpow := (Nat.pow_le_pow_left hredsN Kd).trans (Nat.pow_le_pow_right hN2_pos hKdC)
    exact Nat.mul_le_mul (Nat.mul_le_mul hKdC le_rfl) hpow
  have h3 : ((dChain.zip dChain.tail).foldlM
        (fun (acc : List (Bool × List (Perm (Fin n))))
            (pr : List (Perm (Fin n)) × List (Perm (Fin n))) => do
        let seg ← refineAbelianStepP n pr.1 pr.2
        pure (acc ++ (seg.dropLast.map fun s => (true, s)))) []).cost O ≤
      (n * n + 2) * ((n + 1) * (3 * C * (n * n + 2) * (5 * N ^ 2) ^ C + C * (n * n + 1))) := by
    have hzip_len : (dChain.zip dChain.tail).length ≤ n * n + 2 :=
      ((by simp [List.length_zip] : (dChain.zip dChain.tail).length ≤ dChain.length)).trans hd_len
    refine (cost_foldlM_le_inv O (fun _ => True)
      (c := (n + 1) * (3 * C * (n * n + 2) * (5 * N ^ 2) ^ C + C * (n * n + 1)))
      (fun (acc : List (Bool × List (Perm (Fin n))))
          (pr : List (Perm (Fin n)) × List (Perm (Fin n))) => do
        let seg ← refineAbelianStepP n pr.1 pr.2
        pure (acc ++ (seg.dropLast.map fun s => (true, s))))
      (dChain.zip dChain.tail) [] trivial (fun _ _ _ _ => trivial) fun acc _ pr hpr => ?_).trans
      (Nat.mul_le_mul_right _ hzip_len)
    have hm1 := hd_spec.2.2.1 pr.1 (List.of_mem_zip hpr).1
    have hm2 := hd_spec.2.2.1 pr.2 (List.mem_of_mem_tail (List.of_mem_zip hpr).2)
    have hl1 : pr.1.length ≤ max gens.length (n * n) := hm1.1.trans (by omega)
    have hl2 : pr.2.length ≤ max gens.length (n * n) := hm2.1.trans (by omega)
    simp only [Prog.cost_bind]
    refine (href_cost n gens pr.1 pr.2 hl1 hl2).trans ?_
    have hM_le : n + max gens.length (n * n) + max gens.length (n * n) + n + 2 ≤ 5 * N ^ 2 := by
      have hn : n ≤ N := by omega
      have hnn : n * n ≤ N ^ 2 := hN2_eq ▸ Nat.mul_le_mul hn hn
      have hg : gens.length ≤ N ^ 2 :=
        hN2_eq ▸ ((by omega : gens.length ≤ N).trans (Nat.le_mul_of_pos_right _ hN1))
      have hn2 : n ≤ N ^ 2 := hN2_eq ▸ (hn.trans (Nat.le_mul_of_pos_right _ hN1))
      have hmax : max gens.length (n * n) ≤ N ^ 2 := max_le hg hnn
      have hN2_ge2 : 2 ≤ N ^ 2 :=
        hN2_eq ▸ ((Nat.le_mul_of_pos_right 2 hN1).trans (Nat.mul_le_mul_right N (by omega : 2 ≤ N)))
      omega
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM_le C)) _)
  have h4 : (stepsLinP ((dChain.getLastD reds).length * (n + 1) + 1)).cost O ≤
      (N ^ 2 * (N + 1) + 1) * C := by
    refine (cost_stepsLinP_le O _).trans ?_
    have hlast : (dChain.getLastD reds).length ≤ max gens.length (n * n) := by
      have hm := hd_spec.2.2.1 (dChain.getLastD reds) (getLastD_mem_of_ne_nil hd_spec.1)
      omega
    have hmN : max gens.length (n * n) ≤ N * N := by
      have hn : n ≤ N := by omega
      have hnn : n * n ≤ N * N := Nat.mul_le_mul hn hn
      have hg : gens.length ≤ N * N := (by omega : gens.length ≤ N).trans (Nat.le_mul_of_pos_right _ hN1)
      omega
    have hmul : (dChain.getLastD reds).length * (n + 1) + 1 ≤ N ^ 2 * (N + 1) + 1 :=
      Nat.add_le_add (Nat.mul_le_mul ((hlast.trans hmN).trans_eq hN2_eq) (by omega : n + 1 ≤ N + 1)) le_rfl
    exact Nat.mul_le_mul hmul hstepC
  set K := 12 * C * 5 ^ C + 4 * C + 8
  have hn_le : n + 1 ≤ N := by omega
  have hn2_le : n * n + 2 ≤ N ^ 2 :=
    (by nlinarith : n * n + 2 ≤ (n + 2) * (n + 2)).trans (hnn2.trans_eq hN2_eq)
  have h5p : (5 * N ^ 2) ^ C = 5 ^ C * N ^ (2 * C) := by rw [mul_pow, pow_mul]
  have hN2p : (N ^ 2) ^ C = N ^ (2 * C) := (pow_mul N 2 C).symm
  have hK_pow2C : 2 * C + 8 ≤ K := by omega
  have h5C_pos : 1 ≤ 5 ^ C := Nat.one_le_pow _ _ (by omega)
  have hcalc1 : (findMinimalNormalChainP n gens).cost O ≤
      C * N ^ C + (C * (n * n + 2) * (N ^ 2) ^ C +
        ((n * n + 2) * ((n + 1) * (3 * C * (n * n + 2) * (5 * N ^ 2) ^ C + C * (n * n + 1))) +
        ((N ^ 2 * (N + 1) + 1) * C + 0))) := by
    have hpure0 : ∀ (x : List (Bool × List (Perm (Fin n)))), (pure x : GProg _).cost O = 0 := fun _ => by simp
    simp only [findMinimalNormalChainP, Prog.cost_bind, run_simsReduceP,
      apply_ite (Prog.cost O), hpure0]
    have htail : (if ((dChain.getLastD reds).all fun g => (firstMoved g).isNone) = true then (0 : ℕ) else 0) = 0 := by
      split_ifs <;> rfl
    rw [htail]
    exact Nat.add_le_add h1 (Nat.add_le_add h2 (Nat.add_le_add h3 (Nat.add_le_add h4 le_rfl)))
  have hcalc2 : C * N ^ C + (C * (n * n + 2) * (N ^ 2) ^ C +
        ((n * n + 2) * ((n + 1) * (3 * C * (n * n + 2) * (5 * N ^ 2) ^ C + C * (n * n + 1))) +
        ((N ^ 2 * (N + 1) + 1) * C + 0))) ≤
      C * N ^ (2 * C + 8) + C * N ^ (2 * C + 8) +
        (3 * C * 5 ^ C * N ^ (2 * C + 8) + C * N ^ (2 * C + 8)) +
        3 * C * N ^ (2 * C + 8) := by
    rw [h5p, hN2p]
    have h1a : N ^ C ≤ N ^ (2 * C + 8) := Nat.pow_le_pow_right hN1 (by omega)
    have h2a : (n * n + 2) * N ^ (2 * C) ≤ N ^ (2 * C + 8) := by
      refine (Nat.mul_le_mul_right _ hn2_le).trans ?_
      have heq : N ^ 2 * N ^ (2 * C) = N ^ (2 * C + 2) := by
        rw [← pow_add]; congr 1; omega
      rw [heq]
      exact Nat.pow_le_pow_right hN1 (by omega)
    have h3a : (n * n + 2) * ((n + 1) * ((n * n + 2) * N ^ (2 * C))) ≤ N ^ (2 * C + 8) := by
      have hmul : (n * n + 2) * ((n + 1) * ((n * n + 2) * N ^ (2 * C))) ≤
          N ^ 2 * (N * (N ^ 2 * N ^ (2 * C))) :=
        Nat.mul_le_mul hn2_le (Nat.mul_le_mul hn_le (Nat.mul_le_mul hn2_le le_rfl))
      have heq : N ^ 2 * (N * (N ^ 2 * N ^ (2 * C))) = N ^ (2 * C + 5) := by
        calc N ^ 2 * (N * (N ^ 2 * N ^ (2 * C)))
            = N ^ 2 * (N ^ 1 * (N ^ 2 * N ^ (2 * C))) := by rw [pow_one]
          _ = N ^ (2 + (1 + (2 + 2 * C))) := by simp only [← pow_add]
          _ = N ^ (2 * C + 5) := by congr 1; omega
      exact hmul.trans (heq.le.trans (Nat.pow_le_pow_right hN1 (by omega)))
    have h3b : (n * n + 2) * ((n + 1) * (n * n + 1)) ≤ N ^ (2 * C + 8) := by
      have hn1 : n * n + 1 ≤ N ^ 2 := by omega
      have hmul : (n * n + 2) * ((n + 1) * (n * n + 1)) ≤ N ^ 2 * (N * N ^ 2) :=
        Nat.mul_le_mul hn2_le (Nat.mul_le_mul hn_le hn1)
      have heq : N ^ 2 * (N * N ^ 2) = N ^ 5 := by
        calc N ^ 2 * (N * N ^ 2) = N ^ 2 * (N ^ 1 * N ^ 2) := by rw [pow_one]
          _ = N ^ 5 := by simp only [← pow_add]
      exact hmul.trans (heq.le.trans (Nat.pow_le_pow_right hN1 (by omega)))
    have h4a : N ^ 2 * (N + 1) + 1 ≤ 3 * N ^ (2 * C + 8) := by
      have hN_pow : N ^ 3 ≤ N ^ (2 * C + 8) := Nat.pow_le_pow_right hN1 (by omega)
      have h4a_aux : ∀ m : ℕ, 1 ≤ m → m ^ 2 * (m + 1) + 1 ≤ 3 * m ^ 3 := fun m hm => by nlinarith
      exact (h4a_aux N hN1).trans (Nat.mul_le_mul_left 3 hN_pow)
    have ha1 : C * N ^ C ≤ C * N ^ (2 * C + 8) := Nat.mul_le_mul_left _ h1a
    have ha2 : C * (n * n + 2) * N ^ (2 * C) ≤ C * N ^ (2 * C + 8) := by
      simpa [Nat.mul_assoc] using Nat.mul_le_mul_left C h2a
    have ha3 : (n * n + 2) * ((n + 1) * (3 * C * (n * n + 2) * (5 ^ C * N ^ (2 * C)) + C * (n * n + 1))) ≤
        3 * C * 5 ^ C * N ^ (2 * C + 8) + C * N ^ (2 * C + 8) := by
      have heq : (n * n + 2) * ((n + 1) * (3 * C * (n * n + 2) * (5 ^ C * N ^ (2 * C)) + C * (n * n + 1))) =
          3 * C * 5 ^ C * ((n * n + 2) * ((n + 1) * ((n * n + 2) * N ^ (2 * C)))) +
          C * ((n * n + 2) * ((n + 1) * (n * n + 1))) := by
        generalize (5 ^ C) = P5C
        generalize (N ^ (2 * C)) = N2C
        ring
      rw [heq]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ h3a) (Nat.mul_le_mul_left _ h3b)
    have ha4 : (N ^ 2 * (N + 1) + 1) * C ≤ 3 * C * N ^ (2 * C + 8) :=
      (Nat.mul_le_mul_right C h4a).trans_eq (by generalize (N ^ (2 * C + 8)) = NE; ring)
    have hsum_le := Nat.add_le_add ha1 (Nat.add_le_add ha2 (Nat.add_le_add ha3 (Nat.add_le_add ha4 (le_refl 0))))
    refine hsum_le.trans_eq ?_
    generalize (N ^ (2 * C + 8)) = NE
    generalize (5 ^ C) = P5C
    generalize C = Cv
    ring
  have hcalc3 : C * N ^ (2 * C + 8) + C * N ^ (2 * C + 8) +
        (3 * C * 5 ^ C * N ^ (2 * C + 8) + C * N ^ (2 * C + 8)) +
        3 * C * N ^ (2 * C + 8) ≤ K * N ^ K := by
    have hp := Nat.pow_le_pow_right hN1 hK_pow2C
    have hcoef : 3 * C * 5 ^ C + 6 * C ≤ K := by
      have h2C : 2 * C ≤ 2 * (C * 5 ^ C) := by
        rw [← Nat.mul_assoc]
        exact Nat.le_mul_of_pos_right _ h5C_pos
      have h9 : 2 * C ≤ 9 * (C * 5 ^ C) :=
        h2C.trans (Nat.mul_le_mul_right _ (by omega))
      dsimp only [K]
      rw [Nat.mul_assoc 3, Nat.mul_assoc 12]
      generalize (C * 5 ^ C) = P at h9 ⊢
      omega
    have hsum_eq : C * N ^ (2 * C + 8) + C * N ^ (2 * C + 8) +
        (3 * C * 5 ^ C * N ^ (2 * C + 8) + C * N ^ (2 * C + 8)) +
        3 * C * N ^ (2 * C + 8) = (3 * C * 5 ^ C + 6 * C) * N ^ (2 * C + 8) := by
      generalize (N ^ (2 * C + 8)) = NE
      generalize (5 ^ C) = P5C
      generalize C = Cv
      ring
    exact (le_of_eq hsum_eq).trans ((Nat.mul_le_mul_right _ hcoef).trans (Nat.mul_le_mul_left K hp))
  exact (hcalc1.trans hcalc2).trans hcalc3

end SpecsAndCosts

end GaloisGroups.E2E.Primitive
