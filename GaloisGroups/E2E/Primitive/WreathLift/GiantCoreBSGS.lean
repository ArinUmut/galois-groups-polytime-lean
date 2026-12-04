import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreBase

/-!
# Unified Computable BSGS Stabilizer and Transversal Primitive for `GiantCoreTree`

This module implements a single computable BFS orbit + Schreier-generator + Sims-reduction
primitive (`actionOrbitBFSP`, `actionStabP`) for an arbitrary computable left action
`act : Perm (Fin n) → α → α` with budget `cap : ℕ`, together with its exact correctness
(`actionOrbitBFSP_spec`, `actionStabP_spec`), polynomial cost (`cost_actionStabP`), transversal
composition (`isLeftTransversal_compose`), and the four specializations needed by `GiantCoreTree`:

1. `stabChildP`: child stabilizer `A_{B_0}` and block representatives `g_j` (`cap = d`).
2. `kernelTopP`: top-action kernel `K_A = ker(A → G_top)` and transversal (`cap = 4^d`).
3. `evenTopSubgroupP`: index-`≤ 2` alternating pullback `π⁻¹(A_d)` (`cap = 2`).
4. `transversalStabP`: exact combinatorial stabilizer `W = Stab_A(T_tr)` on `d` coset blocks
   of size `m` (`cap = m^d`), with zero numerical approximation inside BFS.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Computable BFS orbit, Schreier generators, and specializations -/

section ComputableBSGS

/-- One BFS expansion round over `orb` using generator list `syms`, capped at `cap` entries. -/
def actionOrbitExpand {n : ℕ} {α : Type} [DecidableEq α]
    (act : Perm (Fin n) → α → α) (syms : List (Perm (Fin n))) (cap : ℕ)
    (orb : List (α × Perm (Fin n))) : List (α × Perm (Fin n)) :=
  orb.foldl (fun acc p =>
    syms.foldl (fun acc' g =>
      let y := act g p.1
      if acc'.length < cap && !(acc'.any fun q => decide (q.1 = y)) then
        acc' ++ [(y, normPerm (g * p.2))]
      else acc') acc) orb

/-- Iterated BFS expansion for at most `k` rounds, stopping early when `orb` stabilizes. -/
def actionOrbitIter {n : ℕ} {α : Type} [DecidableEq α]
    (act : Perm (Fin n) → α → α) (syms : List (Perm (Fin n))) (cap : ℕ) :
    ℕ → List (α × Perm (Fin n)) → List (α × Perm (Fin n))
  | 0, orb => orb
  | k + 1, orb =>
    let orb' := actionOrbitExpand act syms cap orb
    if orb'.length = orb.length then orb else actionOrbitIter act syms cap k orb'

/-- Raw Schreier generators `t_y⁻¹ * g * t_x` from a BFS orbit transversal `orb`. -/
def actionSchreierGens {n : ℕ} {α : Type} [DecidableEq α]
    (act : Perm (Fin n) → α → α) (gens : List (Perm (Fin n)))
    (orb : List (α × Perm (Fin n))) : List (Perm (Fin n)) :=
  orb.flatMap fun p =>
    gens.filterMap fun g =>
      match orb.find? fun q => decide (q.1 = act g p.1) with
      | none => none
      | some q => some (normPerm (q.2⁻¹ * g * p.2))

/-- Compute the orbit of `x₀` under `⟨gens⟩` acting via `act`, with transversal elements in
`⟨gens⟩`, up to size budget `cap`.

Uncharged local steps: `actionOrbitIter` (`O(cap^2 · |syms| · n)` action evaluations and list
scans, charged by `stepsLinP`) and those of `simsReduceP`. -/
def actionOrbitBFSP {n : ℕ} {α : Type} [DecidableEq α]
    (act : Perm (Fin n) → α → α) (gens : List (Perm (Fin n))) (x₀ : α) (cap : ℕ) :
    GProg (List (α × Perm (Fin n))) := do
  let reds ← simsReduceP gens
  let syms := reds ++ reds.map fun g => normPerm g⁻¹
  stepsLinP ((cap + 1) * (cap + 1) * (syms.length + 1) * (n + 1) + 1)
  pure (actionOrbitIter act syms cap cap [(x₀, 1)])

/-- Compute reduced generators for `Stab_{⟨gens⟩}(x₀)` together with a left-coset orbit
transversal `orb` of size `≤ cap`.

Uncharged local steps: `actionSchreierGens` (`O(|orb| · |reds| · n)`, charged by `stepsLinP`),
plus those of `simsReduceP` and `actionOrbitBFSP`. -/
def actionStabP {n : ℕ} {α : Type} [DecidableEq α]
    (act : Perm (Fin n) → α → α) (gens : List (Perm (Fin n))) (x₀ : α) (cap : ℕ) :
    GProg (List (Perm (Fin n)) × List (α × Perm (Fin n))) := do
  let reds ← simsReduceP gens
  let orb ← actionOrbitBFSP act reds x₀ cap
  let sch := actionSchreierGens act reds orb
  stepsLinP (orb.length * (reds.length + 1) * (n + 1) + 1)
  let stab ← simsReduceP sch
  pure (stab, orb)

/-- Compose two left-coset transversals `ts₁` (`B \ A`) and `ts₂` (`C \ B`). -/
def composeTransversals {n : ℕ} (ts₁ ts₂ : List (Perm (Fin n))) : List (Perm (Fin n)) :=
  ts₁.flatMap fun t₁ => ts₂.map fun t₂ => normPerm (t₁ * t₂)

/-- Specialization 1: child stabilizer `A_{B_{i₀}}` and representatives `g_j ∈ A` mapping `i₀ ↦ j`. -/
def stabChildP (n : ℕ) (cs : List (RootTree n)) (gens : List (Perm (Fin n)))
    (i₀ : Fin cs.length) : GProg (List (Perm (Fin n)) × List (Fin cs.length × Perm (Fin n))) :=
  actionStabP (fun g i => topPermOfTree cs g i) gens i₀ cs.length

/-- Specialization 2: kernel `K_A = ker(A → G_top)` and transversal (budget `cap`). -/
def kernelTopP (n : ℕ) (cs : List (RootTree n)) (gens : List (Perm (Fin n))) (cap : ℕ) :
    GProg (List (Perm (Fin n)) × List (List (Fin cs.length) × Perm (Fin n))) :=
  actionStabP (fun g l => l.map (topPermOfTree cs g)) gens (List.finRange cs.length) cap

/-- Specialization 3: index-`≤ 2` even top-action subgroup `π⁻¹(A_d)` (`cap = 2`). -/
def evenTopSubgroupP (n : ℕ) (cs : List (RootTree n)) (gens : List (Perm (Fin n))) :
    GProg (List (Perm (Fin n)) × List (Bool × Perm (Fin n))) :=
  actionStabP (fun g b => if Equiv.Perm.sign (topPermOfTree cs g) = -1 then !b else b) gens false 2

/-- Pure left action of `h ∈ H_1` on left-coset index `i : Fin m` of `U_0` given `u0Chain` and
`u0Cosets` (`m = u0Cosets.length`). -/
def cosetActionIdx {n : ℕ} (u0Chain : StabChain n) (u0Cosets : List (Perm (Fin n)))
    (h : Perm (Fin n)) (i : Fin u0Cosets.length) : Fin u0Cosets.length :=
  let t := u0Cosets[i]
  ((List.finRange u0Cosets.length).find? fun j =>
    memChain u0Chain (normPerm (u0Cosets[j]⁻¹ * h * t))).getD i

/-- Pure left action of `g ∈ A` on a transversal selection `f : List (Fin m)` of length `d`
in Subcase III.2: the `j'`-th entry is transported from block `j = (topPerm g)⁻¹ j'`. -/
def transSelectAct {n : ℕ} (cs : List (RootTree n)) (blockReps : Fin cs.length → Perm (Fin n))
    (u0Chain : StabChain n) (u0Cosets : List (Perm (Fin n)))
    (g : Perm (Fin n)) (f : List (Fin u0Cosets.length)) : List (Fin u0Cosets.length) :=
  if hm : 0 < u0Cosets.length then
    if f.length = cs.length then
      let τ := topPermOfTree cs g
      (List.finRange cs.length).map fun j' =>
        let j := τ⁻¹ j'
        let h := normPerm ((blockReps j')⁻¹ * g * blockReps j)
        cosetActionIdx u0Chain u0Cosets h (f.getD j.1 ⟨0, hm⟩)
    else f
  else f

/-- Specialization 4: Subcase III.2 stabilizer `W = Stab_A(T_tr)` and transversal (`cap = m^d`). -/
def transversalStabP (n : ℕ) (cs : List (RootTree n)) (blockReps : Fin cs.length → Perm (Fin n))
    (u0Chain : StabChain n) (u0Cosets : List (Perm (Fin n)))
    (gens : List (Perm (Fin n))) :
    GProg (List (Perm (Fin n)) × List (List (Fin u0Cosets.length) × Perm (Fin n))) :=
  if hm : 0 < u0Cosets.length then
    actionStabP (transSelectAct cs blockReps u0Chain u0Cosets) gens
      (List.replicate cs.length ⟨0, hm⟩) (u0Cosets.length ^ cs.length)
  else
    pure (gens, [])

/-- info: GaloisGroups.E2E.Primitive.actionOrbitBFSP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.actionOrbitBFSP

/-- info: GaloisGroups.E2E.Primitive.actionStabP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.actionStabP

/-- info: GaloisGroups.E2E.Primitive.composeTransversals is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.composeTransversals

/-- info: GaloisGroups.E2E.Primitive.stabChildP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.stabChildP

/-- info: GaloisGroups.E2E.Primitive.kernelTopP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.kernelTopP

/-- info: GaloisGroups.E2E.Primitive.evenTopSubgroupP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.evenTopSubgroupP

/-- info: GaloisGroups.E2E.Primitive.transversalStabP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.transversalStabP

end ComputableBSGS

/-! ## 2. Correctness of `actionOrbitBFSP`, `actionStabP`, and transversal composition -/

section BSGSSpec

/-- Left-action predicate for `act` restricted to a subgroup `A ≤ Perm (Fin n)`. -/
def IsLeftActionOn {n : ℕ} {α : Type} (A : Subgroup (Perm (Fin n)))
    (act : Perm (Fin n) → α → α) : Prop :=
  (∀ x, act 1 x = x) ∧
  (∀ g₁ g₂, g₁ ∈ A → g₂ ∈ A → ∀ x, act (g₁ * g₂) x = act g₁ (act g₂ x))

/-- Pointwise stabilizer `{g ∈ A | act g x₀ = x₀}` of a left action on `A`. -/
def stabOfAct {n : ℕ} {α : Type} {A : Subgroup (Perm (Fin n))}
    {act : Perm (Fin n) → α → α} (hact : IsLeftActionOn A act) (x₀ : α) :
    Subgroup (Perm (Fin n)) where
  carrier := {g | g ∈ A ∧ act g x₀ = x₀}
  one_mem' := ⟨A.one_mem, hact.1 x₀⟩
  mul_mem' := fun {g₁ g₂} h1 h2 =>
    ⟨A.mul_mem h1.1 h2.1, by rw [hact.2 g₁ g₂ h1.1 h2.1 x₀, h2.2, h1.2]⟩
  inv_mem' := fun {g} hg =>
    ⟨A.inv_mem hg.1, by
      have h := hact.2 g⁻¹ g (A.inv_mem hg.1) hg.1 x₀
      rw [inv_mul_cancel, hact.1, hg.2] at h
      exact h.symm⟩

/-- Exact left-coset transversal predicate for `U ≤ A`: elements of `ts` lie in `A`, are pairwise
in distinct left cosets of `U`, and cover all of `A`. -/
def IsLeftTransversal {n : ℕ} (A U : Subgroup (Perm (Fin n))) (ts : List (Perm (Fin n))) : Prop :=
  (∀ t ∈ ts, t ∈ A) ∧
  ts.Nodup ∧
  (∀ t₁ ∈ ts, ∀ t₂ ∈ ts, t₁⁻¹ * t₂ ∈ U → t₁ = t₂) ∧
  (∀ g ∈ A, ∃ t ∈ ts, t⁻¹ * g ∈ U)

theorem isLeftTransversal_self {n : ℕ} (A : Subgroup (Perm (Fin n))) :
    IsLeftTransversal A A [1] :=
  ⟨fun t ht => by simp at ht; subst ht; exact A.one_mem,
   List.nodup_singleton 1,
   fun t₁ h1 t₂ h2 _ => by simp at h1 h2; rw [h1, h2],
   fun g hg => ⟨1, by simp, by simpa using hg⟩⟩

theorem isLeftTransversal_compose {n : ℕ} {A B C : Subgroup (Perm (Fin n))}
    (hBC : C ≤ B) (hBA : B ≤ A)
    {ts₁ ts₂ : List (Perm (Fin n))}
    (h1 : IsLeftTransversal A B ts₁) (h2 : IsLeftTransversal B C ts₂) :
    IsLeftTransversal A C (composeTransversals ts₁ ts₂) := by
  obtain ⟨h1A, h1nd, h1disj, h1cov⟩ := h1
  obtain ⟨h2B, h2nd, h2disj, h2cov⟩ := h2
  have hmem_iff : ∀ t, t ∈ composeTransversals ts₁ ts₂ ↔
      ∃ t₁ ∈ ts₁, ∃ t₂ ∈ ts₂, t = t₁ * t₂ := by
    intro t; simp only [composeTransversals, List.mem_flatMap, List.mem_map, normPerm_eq]
    exact ⟨fun ⟨a, ha, b, hb, h⟩ => ⟨a, ha, b, hb, h.symm⟩,
           fun ⟨a, ha, b, hb, h⟩ => ⟨a, ha, b, hb, h.symm⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht; obtain ⟨t₁, h1m, t₂, h2m, rfl⟩ := (hmem_iff t).1 ht
    exact A.mul_mem (h1A t₁ h1m) (hBA (h2B t₂ h2m))
  · -- `Nodup` from coset disjointness!
    have hinj : ∀ a₁ ∈ ts₁, ∀ a₂ ∈ ts₁, ∀ b₁ ∈ ts₂, ∀ b₂ ∈ ts₂,
        normPerm (a₁ * b₁) = normPerm (a₂ * b₂) → a₁ = a₂ ∧ b₁ = b₂ := by
      intro a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq
      rw [normPerm_eq, normPerm_eq] at heq
      have hBmem : a₁⁻¹ * a₂ ∈ B := by
        have : a₁⁻¹ * a₂ = b₁ * b₂⁻¹ := by
          calc a₁⁻¹ * a₂ = a₁⁻¹ * (a₂ * b₂) * b₂⁻¹ := by group
            _ = a₁⁻¹ * (a₁ * b₁) * b₂⁻¹ := by rw [← heq]
            _ = b₁ * b₂⁻¹ := by group
        rw [this]; exact B.mul_mem (h2B b₁ hb₁) (B.inv_mem (h2B b₂ hb₂))
      have ha : a₁ = a₂ := h1disj a₁ ha₁ a₂ ha₂ hBmem
      subst ha
      have hb : b₁ = b₂ := mul_left_cancel heq
      exact ⟨rfl, hb⟩
    unfold composeTransversals
    rw [List.nodup_flatMap]
    refine ⟨fun a ha => h2nd.map fun b₁ b₂ h => ?_, ?_⟩
    · rw [normPerm_eq, normPerm_eq] at h; exact mul_left_cancel h
    · refine h1nd.imp_of_mem fun {a₁ a₂} ha₁ ha₂ hne => ?_
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨b₁, hb₁, rfl⟩ := List.mem_map.1 hx₁
      obtain ⟨b₂, hb₂, heq⟩ := List.mem_map.1 hx₂
      exact hne (hinj a₂ ha₂ a₁ ha₁ b₂ hb₂ b₁ hb₁ heq).1.symm
  · intro x hx y hy hC
    obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := (hmem_iff x).1 hx
    obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := (hmem_iff y).1 hy
    have hBmem : a₁⁻¹ * a₂ ∈ B := by
      have : a₁⁻¹ * a₂ = b₁ * ((a₁ * b₁)⁻¹ * (a₂ * b₂)) * b₂⁻¹ := by group
      rw [this]; exact B.mul_mem (B.mul_mem (h2B b₁ hb₁) (hBC hC)) (B.inv_mem (h2B b₂ hb₂))
    have ha : a₁ = a₂ := h1disj a₁ ha₁ a₂ ha₂ hBmem
    subst ha
    have hC' : b₁⁻¹ * b₂ ∈ C := by
      have : b₁⁻¹ * b₂ = (a₁ * b₁)⁻¹ * (a₁ * b₂) := by group
      rw [this]; exact hC
    have hb : b₁ = b₂ := h2disj b₁ hb₁ b₂ hb₂ hC'
    rw [hb]
  · intro g hg
    obtain ⟨t₁, ht₁, h1B⟩ := h1cov g hg
    obtain ⟨t₂, ht₂, h2C⟩ := h2cov (t₁⁻¹ * g) h1B
    refine ⟨t₁ * t₂, (hmem_iff _).2 ⟨t₁, ht₁, t₂, ht₂, rfl⟩, ?_⟩
    have : (t₁ * t₂)⁻¹ * g = t₂⁻¹ * (t₁⁻¹ * g) := by group
    rw [this]; exact h2C

theorem isLeftTransversal_length_eq_relIndex {n : ℕ} {A U : Subgroup (Perm (Fin n))}
    (_hUA : U ≤ A) {ts : List (Perm (Fin n))} (ht : IsLeftTransversal A U ts) :
    ts.length = U.relIndex A := by
  obtain ⟨hA, hnd, hdisj, hcov⟩ := ht
  let f : Fin ts.length → (A ⧸ U.subgroupOf A) := fun i =>
    QuotientGroup.mk ⟨ts[i], hA ts[i] (List.getElem_mem _)⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro i j hij
      have hrel : (⟨ts[i], hA _ (List.getElem_mem _)⟩ : A)⁻¹ * ⟨ts[j], hA _ (List.getElem_mem _)⟩ ∈
          U.subgroupOf A := QuotientGroup.eq.1 hij
      have hU : ts[i]⁻¹ * ts[j] ∈ U := hrel
      have heq := hdisj ts[i] (List.getElem_mem _) ts[j] (List.getElem_mem _) hU
      exact (List.nodup_iff_injective_getElem.1 hnd) heq
    · intro q
      induction q using QuotientGroup.induction_on with | H g =>
      obtain ⟨t, ht_mem, htU⟩ := hcov g.1 g.2
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht_mem
      refine ⟨⟨i, hi⟩, ?_⟩
      exact QuotientGroup.eq.2 htU
  have hcard : Nat.card (Fin ts.length) = Nat.card (A ⧸ U.subgroupOf A) :=
    Nat.card_congr (Equiv.ofBijective f hbij)
  simpa [Subgroup.relIndex, Subgroup.index] using hcard

theorem composeTransversals_length {n : ℕ} (ts₁ ts₂ : List (Perm (Fin n))) :
    (composeTransversals ts₁ ts₂).length = ts₁.length * ts₂.length := by
  unfold composeTransversals
  induction ts₁ with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons]; ring

theorem composeTransversals_head? {n : ℕ} {ts₁ ts₂ : List (Perm (Fin n))}
    (h1 : ts₁.head? = some 1) (h2 : ts₂.head? = some 1) :
    (composeTransversals ts₁ ts₂).head? = some 1 := by
  cases ts₁ with
  | nil => simp at h1
  | cons a tl₁ =>
    cases ts₂ with
    | nil => simp at h2
    | cons b tl₂ =>
      simp only [List.head?_cons, Option.some.injEq] at h1 h2
      subst h1; subst h2
      simp [composeTransversals, normPerm_eq]

theorem actionOrbitBFSP_head? (O : GOracle) {n : ℕ} {α : Type} [DecidableEq α]
    (act : Perm (Fin n) → α → α) (gens : List (Perm (Fin n))) (x₀ : α) (cap : ℕ) :
    ((actionOrbitBFSP act gens x₀ cap).run O).head? = some (x₀, 1) := by
  have hexp : ∀ (syms : List (Perm (Fin n))) (l : List (α × Perm (Fin n))),
      l.head? = some (x₀, 1) → (actionOrbitExpand act syms cap l).head? = some (x₀, 1) := by
    intro syms l hl
    have houter : ∀ (ps acc : List (α × Perm (Fin n))),
        acc.head? = some (x₀, 1) →
        (ps.foldl (fun acc p => syms.foldl (fun acc' g =>
          let y := act g p.1
          if acc'.length < cap && !(acc'.any fun q => decide (q.1 = y)) then
            acc' ++ [(y, normPerm (g * p.2))]
          else acc') acc) acc).head? = some (x₀, 1) := by
      intro ps; induction ps with
      | nil => intro acc ha; exact ha
      | cons p tl ih =>
        intro acc ha; simp only [List.foldl_cons]
        refine ih _ ?_
        have hinner : ∀ (gs : List (Perm (Fin n))) (a : List (α × Perm (Fin n))),
            a.head? = some (x₀, 1) →
            (gs.foldl (fun acc' g =>
              let y := act g p.1
              if acc'.length < cap && !(acc'.any fun q => decide (q.1 = y)) then
                acc' ++ [(y, normPerm (g * p.2))]
              else acc') a).head? = some (x₀, 1) := by
          intro gs; induction gs with
          | nil => intro a ha'; exact ha'
          | cons g tlg ihg =>
            intro a ha'; simp only [List.foldl_cons]
            split_ifs
            · refine ihg _ ?_; cases a with
              | nil => simp at ha'
              | cons hd tl' => simpa using ha'
            · exact ihg _ ha'
        exact hinner syms acc ha
    exact houter l l hl
  have hiter : ∀ (syms : List (Perm (Fin n))) (k : ℕ) (l : List (α × Perm (Fin n))),
      l.head? = some (x₀, 1) → (actionOrbitIter act syms cap k l).head? = some (x₀, 1) := by
    intro syms k; induction k with
    | zero => intro l hl; exact hl
    | succ k ih =>
      intro l hl; simp only [actionOrbitIter]
      split_ifs; · exact hl
      · exact ih _ (hexp syms l hl)
  simp only [actionOrbitBFSP, Prog.run_bind, run_simsReduceP, Prog.run_pure']
  exact hiter _ cap [(x₀, 1)] rfl

theorem actionStabP_cosets_head? (O : GOracle) {n : ℕ} {α : Type} [DecidableEq α]
    (act : Perm (Fin n) → α → α) (gens : List (Perm (Fin n))) (x₀ : α) (cap : ℕ) :
    (((actionStabP act gens x₀ cap).run O).2.map Prod.snd).head? = some 1 := by
  simp only [actionStabP, Prog.run_bind, run_simsReduceP, Prog.run_pure']
  rw [List.head?_map, actionOrbitBFSP_head?]
  rfl

/-- Invariant for `actionOrbitExpand`: prefix-extending, valid entries in `A`, distinct keys, length `≤ cap`. -/
private def OrbitInv {n : ℕ} {α : Type} (A : Subgroup (Perm (Fin n)))
    (act : Perm (Fin n) → α → α) (x₀ : α) (cap : ℕ) (orb : List (α × Perm (Fin n))) : Prop :=
  (orb.map Prod.fst).Nodup ∧
  orb.length ≤ cap ∧
  (∀ p ∈ orb, p.2 ∈ A ∧ act p.2 x₀ = p.1) ∧
  (x₀, 1) ∈ orb

private theorem actionOrbitExpand_spec {n : ℕ} {α : Type} [DecidableEq α]
    {A : Subgroup (Perm (Fin n))} {act : Perm (Fin n) → α → α} (hact : IsLeftActionOn A act)
    {syms : List (Perm (Fin n))} (hsyms : ∀ g ∈ syms, g ∈ A) (x₀ : α) (cap : ℕ)
    {orb : List (α × Perm (Fin n))} (hinv : OrbitInv A act x₀ cap orb) :
    let orb' := actionOrbitExpand act syms cap orb
    OrbitInv A act x₀ cap orb' ∧
    orb.length ≤ orb'.length ∧
    (∀ p ∈ orb, p ∈ orb') ∧
    (orb'.length = orb.length → orb.length < cap →
      ∀ p ∈ orb, ∀ g ∈ syms, ∃ q ∈ orb, q.1 = act g p.1) := by
  -- Inner fold over `syms` for a single point `p`
  have hinner : ∀ (gs : List (Perm (Fin n))) (hgs : ∀ g ∈ gs, g ∈ A)
      (p : α × Perm (Fin n)) (hp : p.2 ∈ A ∧ act p.2 x₀ = p.1)
      (acc : List (α × Perm (Fin n))) (hacc : OrbitInv A act x₀ cap acc),
      let res := gs.foldl (fun acc' g =>
        let y := act g p.1
        if acc'.length < cap && !(acc'.any fun q => decide (q.1 = y)) then
          acc' ++ [(y, normPerm (g * p.2))]
        else acc') acc
      OrbitInv A act x₀ cap res ∧
      acc.length ≤ res.length ∧
      (∀ q ∈ acc, q ∈ res) ∧
      (res.length = acc.length → acc.length < cap →
        ∀ g ∈ gs, ∃ q ∈ acc, q.1 = act g p.1) := by
    intro gs
    induction gs with
    | nil =>
      intro _ _ _ acc hacc
      exact ⟨hacc, le_rfl, fun _ h => h, fun _ _ _ h => by cases h⟩
    | cons g tl ih =>
      intro hgs p hp acc hacc
      simp only [List.foldl_cons]
      have hgA : g ∈ A := hgs g (by simp)
      set y := act g p.1
      by_cases hadd : acc.length < cap ∧ ∀ q ∈ acc, q.1 ≠ y
      · have hcond : (acc.length < cap && !(acc.any fun q => decide (q.1 = y))) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false]
          exact ⟨hadd.1, fun q hq => by simp [hadd.2 q hq]⟩
        simp only [hcond, ↓reduceIte]
        have hacc1 : OrbitInv A act x₀ cap (acc ++ [(y, normPerm (g * p.2))]) := by
          obtain ⟨hnd, hlen, hval, hx0⟩ := hacc
          refine ⟨?_, by simp; omega, ?_, List.mem_append_left _ hx0⟩
          · rw [List.map_append, List.nodup_append]
            refine ⟨hnd, List.nodup_singleton _, fun a ha b hb => ?_⟩
            simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
            obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
            exact hb ▸ hadd.2 q hq
          · intro q hq
            rcases List.mem_append.1 hq with hq | hq
            · exact hval q hq
            · simp only [List.mem_singleton] at hq; subst hq
              rw [normPerm_eq]
              exact ⟨A.mul_mem hgA hp.1, by rw [hact.2 g p.2 hgA hp.1 x₀, hp.2]⟩
        obtain ⟨hi1, hi2, hi3, -⟩ := ih (fun g' hg' => hgs g' (by simp [hg'])) p hp _ hacc1
        refine ⟨hi1, (by simp : acc.length ≤ (acc ++ [(y, normPerm (g * p.2))]).length).trans hi2,
          fun q hq => hi3 q (List.mem_append_left _ hq), fun heq => by
            simp only [List.length_append, List.length_cons, List.length_nil] at hi2; omega⟩
      · have hcond : (acc.length < cap && !(acc.any fun q => decide (q.1 = y))) = false := by
          by_contra ht
          have ht' : (acc.length < cap && !(acc.any fun q => decide (q.1 = y))) = true :=
            Bool.eq_true_of_not_eq_false ht
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false] at ht'
          exact hadd ⟨ht'.1, fun q hq heq => by have := ht'.2 q hq; simp [heq] at this⟩
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hi1, hi2, hi3, hi4⟩ := ih (fun g' hg' => hgs g' (by simp [hg'])) p hp acc hacc
        refine ⟨hi1, hi2, hi3, fun heq hlt g' hg' => ?_⟩
        rcases List.mem_cons.1 hg' with rfl | hg'
        · by_contra hno; push Not at hno
          exact hadd ⟨hlt, hno⟩
        · exact hi4 heq hlt g' hg'
  -- Outer fold over `orb`
  have houter : ∀ (ps : List (α × Perm (Fin n))) (hps : ∀ p ∈ ps, p.2 ∈ A ∧ act p.2 x₀ = p.1)
      (acc : List (α × Perm (Fin n))) (hacc : OrbitInv A act x₀ cap acc),
      let res := ps.foldl (fun acc p =>
        syms.foldl (fun acc' g =>
          let y := act g p.1
          if acc'.length < cap && !(acc'.any fun q => decide (q.1 = y)) then
            acc' ++ [(y, normPerm (g * p.2))]
          else acc') acc) acc
      OrbitInv A act x₀ cap res ∧
      acc.length ≤ res.length ∧
      (∀ q ∈ acc, q ∈ res) ∧
      (res.length = acc.length → acc.length < cap →
        ∀ p ∈ ps, ∀ g ∈ syms, ∃ q ∈ acc, q.1 = act g p.1) := by
    intro ps
    induction ps with
    | nil =>
      intro _ acc hacc
      exact ⟨hacc, le_rfl, fun _ h => h, fun _ _ _ h => by cases h⟩
    | cons p tl ih =>
      intro hps acc hacc
      simp only [List.foldl_cons]
      obtain ⟨h1, h2, h3, h4⟩ := hinner syms hsyms p (hps p (by simp)) acc hacc
      obtain ⟨k1, k2, k3, k4⟩ := ih (fun q hq => hps q (by simp [hq])) _ h1
      refine ⟨k1, h2.trans k2, fun q hq => k3 q (h3 q hq), fun heq hlt p' hp' g hg => ?_⟩
      have hlen_mid : (syms.foldl (fun acc' g =>
          let y := act g p.1
          if acc'.length < cap && !(acc'.any fun q => decide (q.1 = y)) then
            acc' ++ [(y, normPerm (g * p.2))]
          else acc') acc).length = acc.length := by
        dsimp only at h2 k2 heq ⊢
        omega
      rcases List.mem_cons.1 hp' with rfl | hp'
      · exact h4 hlen_mid hlt g hg
      · obtain ⟨q, hq_mid, hq_eq⟩ := k4 (by dsimp only at hlen_mid ⊢; omega) (by dsimp only at hlen_mid ⊢; omega) p' hp' g hg
        -- Since `res_mid` has same length as `acc` and `acc ⊆ res_mid` and `acc` has nodup keys, `res_mid = acc`!
        have hsub : acc ⊆ syms.foldl (fun acc' g =>
            let y := act g p.1
            if acc'.length < cap && !(acc'.any fun q => decide (q.1 = y)) then
              acc' ++ [(y, normPerm (g * p.2))]
            else acc') acc := h3
        have hnd_acc : acc.Nodup := hacc.1.of_map _
        have hperm : acc.toFinset = (syms.foldl (fun acc' g =>
            let y := act g p.1
            if acc'.length < cap && !(acc'.any fun q => decide (q.1 = y)) then
              acc' ++ [(y, normPerm (g * p.2))]
            else acc') acc).toFinset := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx; exact List.mem_toFinset.2 (hsub (List.mem_toFinset.1 hx))
          · rw [List.toFinset_card_of_nodup hnd_acc, List.toFinset_card_of_nodup (h1.1.of_map _), hlen_mid]
        have hq_acc : q ∈ acc := List.mem_toFinset.1 (hperm ▸ List.mem_toFinset.2 hq_mid)
        exact ⟨q, hq_acc, hq_eq⟩
  exact houter orb hinv.2.2.1 orb hinv

/-- **Correctness of `actionOrbitBFSP`**: whenever the true `⟨gens⟩`-orbit of `x₀` fits inside
a finite set of cardinality `≤ cap` (`1 ≤ cap`), `actionOrbitBFSP` returns the exact orbit with
left-coset transversal elements in `⟨gens⟩`. -/
theorem actionOrbitBFSP_spec (O : GOracle) {n : ℕ} {α : Type} [DecidableEq α]
    {act : Perm (Fin n) → α → α} {gens : List (Perm (Fin n))} {x₀ : α} {cap : ℕ}
    (hcap : 1 ≤ cap)
    (hact : IsLeftActionOn (genGroup gens) act)
    (hfin : ∃ S : Finset α, S.card ≤ cap ∧ ∀ g ∈ genGroup gens, act g x₀ ∈ S) :
    let orb := (actionOrbitBFSP act gens x₀ cap).run O
    (orb.map Prod.fst).Nodup ∧
    orb.length ≤ cap ∧
    (∀ p ∈ orb, p.2 ∈ genGroup gens ∧ act p.2 x₀ = p.1) ∧
    (∀ g ∈ genGroup gens, ∃ p ∈ orb, p.1 = act g x₀) ∧
    IsLeftTransversal (genGroup gens) (stabOfAct hact x₀) (orb.map Prod.snd) := by
  intro orb
  simp only [orb, actionOrbitBFSP, Prog.run_bind, run_simsReduceP, Prog.run_pure']
  set reds := tableGens (sims [] gens)
  have hreds : genGroup reds = genGroup gens := by
    simpa [run_simsReduceP] using (simsReduceP_spec O gens).1
  set syms := reds ++ reds.map fun g => normPerm g⁻¹
  have hsyms_mem : ∀ g ∈ syms, g ∈ genGroup gens := by
    intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact hreds ▸ mem_genGroup_of_mem hg
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hg
      rw [normPerm_eq]
      exact (genGroup gens).inv_mem (hreds ▸ mem_genGroup_of_mem hr)
  -- Closure of `actionOrbitIter` once `k + orb.length ≥ cap`
  have hiter : ∀ (k : ℕ) (cur : List (α × Perm (Fin n))),
      OrbitInv (genGroup gens) act x₀ cap cur →
      cap ≤ cur.length + k →
      let res := actionOrbitIter act syms cap k cur
      OrbitInv (genGroup gens) act x₀ cap res ∧
      (res.length < cap → ∀ p ∈ res, ∀ g ∈ syms, ∃ q ∈ res, q.1 = act g p.1) := by
    intro k
    induction k with
    | zero =>
      intro cur hcur hle
      exact ⟨hcur, fun hlt => by simp only [actionOrbitIter] at hlt; omega⟩
    | succ k ih =>
      intro cur hcur hle
      simp only [actionOrbitIter]
      obtain ⟨h1, h2, h3, h4⟩ := actionOrbitExpand_spec hact hsyms_mem x₀ cap hcur
      split_ifs with heq
      · exact ⟨hcur, fun hlt => h4 heq hlt⟩
      · have hgt : cur.length + 1 ≤ (actionOrbitExpand act syms cap cur).length := by omega
        exact ih _ h1 (by omega)
  have hinit : OrbitInv (genGroup gens) act x₀ cap [(x₀, 1)] :=
    ⟨List.nodup_singleton _, by simpa using hcap,
     fun p hp => by simp at hp; subst hp; exact ⟨(genGroup gens).one_mem, hact.1 x₀⟩,
     by simp⟩
  obtain ⟨hinv, hclosed_lt⟩ := hiter cap [(x₀, 1)] hinit (by simp)
  set res := actionOrbitIter act syms cap cap [(x₀, 1)]
  -- Show `res` covers the entire orbit `{act g x₀ | g ∈ genGroup gens}`!
  have hcov : ∀ g ∈ genGroup gens, ∃ p ∈ res, p.1 = act g x₀ := by
    by_cases hlt : res.length < cap
    · have hcl := hclosed_lt hlt
      have hstep : ∀ u ∈ Subgroup.closure {x | x ∈ reds},
          (∀ p ∈ res, ∃ q ∈ res, q.1 = act u p.1) ∧
          (∀ p ∈ res, ∃ q ∈ res, q.1 = act u⁻¹ p.1) := by
        intro u hu
        induction hu using Subgroup.closure_induction with
        | mem r hr =>
          refine ⟨fun p hp => hcl p hp r (List.mem_append_left _ hr), fun p hp => ?_⟩
          have hrmem : normPerm r⁻¹ ∈ syms :=
            List.mem_append_right _ (List.mem_map.2 ⟨r, hr, rfl⟩)
          obtain ⟨q, hq, hq_eq⟩ := hcl p hp (normPerm r⁻¹) hrmem
          rw [normPerm_eq] at hq_eq
          exact ⟨q, hq, hq_eq⟩
        | one =>
          exact ⟨fun p hp => ⟨p, hp, (hact.1 p.1).symm⟩,
            fun p hp => ⟨p, hp, by rw [inv_one, hact.1]⟩⟩
        | mul u₁ u₂ hu₁ hu₂ ih₁ ih₂ =>
          have hu₁' : u₁ ∈ genGroup gens := hreds ▸ hu₁
          have hu₂' : u₂ ∈ genGroup gens := hreds ▸ hu₂
          refine ⟨fun p hp => ?_, fun p hp => ?_⟩
          · obtain ⟨q₂, hq₂, hq₂_eq⟩ := ih₂.1 p hp
            obtain ⟨q₁, hq₁, hq₁_eq⟩ := ih₁.1 q₂ hq₂
            exact ⟨q₁, hq₁, by rw [hq₁_eq, hq₂_eq, hact.2 u₁ u₂ hu₁' hu₂']⟩
          · obtain ⟨q₁, hq₁, hq₁_eq⟩ := ih₁.2 p hp
            obtain ⟨q₂, hq₂, hq₂_eq⟩ := ih₂.2 q₁ hq₁
            exact ⟨q₂, hq₂, by
              rw [hq₂_eq, hq₁_eq, mul_inv_rev,
                hact.2 u₂⁻¹ u₁⁻¹ ((genGroup gens).inv_mem hu₂') ((genGroup gens).inv_mem hu₁')]⟩
        | inv _ _ ih => exact ⟨ih.2, fun p hp => by simpa using ih.1 p hp⟩
      intro g hg
      have hgr : g ∈ Subgroup.closure {x | x ∈ reds} := by
        change g ∈ genGroup reds; rw [hreds]; exact hg
      exact (hstep g hgr).1 (x₀, 1) hinv.2.2.2
    · -- `res.length = cap`, so `(res.map Prod.fst).toFinset = S` by cardinality!
      have hlen_eq : res.length = cap := by have := hinv.2.1; omega
      obtain ⟨S, hScard, hSmem⟩ := hfin
      have hsub : (res.map Prod.fst).toFinset ⊆ S := by
        intro y hy
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
        obtain ⟨hpA, hpact⟩ := hinv.2.2.1 p hp
        rw [← hpact]; exact hSmem p.2 hpA
      have hEqS : (res.map Prod.fst).toFinset = S := by
        apply Finset.eq_of_subset_of_card_le hsub
        rw [List.toFinset_card_of_nodup hinv.1, List.length_map, hlen_eq]
        exact hScard
      intro g hg
      have hmem : act g x₀ ∈ (res.map Prod.fst).toFinset := hEqS.symm ▸ hSmem g hg
      obtain ⟨p, hp, hpeq⟩ := List.mem_map.1 (List.mem_toFinset.1 hmem)
      exact ⟨p, hp, hpeq⟩
  refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, hcov, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
    exact (hinv.2.2.1 p hp).1
  · -- `Nodup` of `res.map Prod.snd` follows from `Nodup` of `res.map Prod.fst`
    have hnd_p : res.Nodup := hinv.1.of_map _
    refine hnd_p.map_on fun p₁ hp₁ p₂ hp₂ heq => ?_
    have h1 := (hinv.2.2.1 p₁ hp₁).2
    have h2 := (hinv.2.2.1 p₂ hp₂).2
    have hfst : p₁.1 = p₂.1 := h1.symm.trans ((congrArg (fun g => act g x₀) heq).trans h2)
    exact Prod.ext hfst heq
  · intro t₁ h1 t₂ h2 hstab
    obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.1 h1
    obtain ⟨p₂, hp₂, rfl⟩ := List.mem_map.1 h2
    have h1v := hinv.2.2.1 p₁ hp₁
    have h2v := hinv.2.2.1 p₂ hp₂
    have hact_eq : act p₁.2 x₀ = act p₂.2 x₀ := by
      have h := hact.2 p₁.2 (p₁.2⁻¹ * p₂.2) h1v.1 ((genGroup gens).mul_mem ((genGroup gens).inv_mem h1v.1) h2v.1) x₀
      have hmul : p₁.2 * (p₁.2⁻¹ * p₂.2) = p₂.2 := by group
      rw [hmul, hstab.2] at h
      exact h.symm
    have hfst : p₁.1 = p₂.1 := h1v.2.symm.trans (hact_eq.trans h2v.2)
    have hpeq : p₁ = p₂ := by
      obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.1 hp₁
      obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.1 hp₂
      have hidx : (⟨i₁, by simpa using hi₁⟩ : Fin (res.map Prod.fst).length) = ⟨i₂, by simpa using hi₂⟩ :=
        (List.nodup_iff_injective_getElem.1 hinv.1) (by simpa using hfst)
      have : i₁ = i₂ := congrArg Fin.val hidx
      subst this; rfl
    exact congrArg Prod.snd hpeq
  · intro g hg
    obtain ⟨p, hp, hpeq⟩ := hcov g hg
    have hpv := hinv.2.2.1 p hp
    refine ⟨p.2, List.mem_map.2 ⟨p, hp, rfl⟩, (genGroup gens).mul_mem ((genGroup gens).inv_mem hpv.1) hg, ?_⟩
    rw [hact.2 p.2⁻¹ g ((genGroup gens).inv_mem hpv.1) hg x₀, ← hpeq, ← hpv.2,
      ← hact.2 p.2⁻¹ p.2 ((genGroup gens).inv_mem hpv.1) hpv.1 x₀, inv_mul_cancel, hact.1]

/-- **Correctness of `actionStabP` (Schreier's Lemma)**: returns reduced generators of
`Stab_{⟨gens⟩}(x₀)` of length `≤ n^2` together with the exact orbit transversal `orb`. -/
theorem actionStabP_spec (O : GOracle) {n : ℕ} {α : Type} [DecidableEq α]
    {act : Perm (Fin n) → α → α} {gens : List (Perm (Fin n))} {x₀ : α} {cap : ℕ}
    (hcap : 1 ≤ cap)
    (hact : IsLeftActionOn (genGroup gens) act)
    (hfin : ∃ S : Finset α, S.card ≤ cap ∧ ∀ g ∈ genGroup gens, act g x₀ ∈ S) :
    let res := (actionStabP act gens x₀ cap).run O
    genGroup res.1 = stabOfAct hact x₀ ∧
    res.1.length ≤ n * n ∧
    (res.2.map Prod.fst).Nodup ∧
    res.2.length ≤ cap ∧
    (∀ p ∈ res.2, p.2 ∈ genGroup gens ∧ act p.2 x₀ = p.1) ∧
    (∀ g ∈ genGroup gens, ∃ p ∈ res.2, p.1 = act g x₀) ∧
    IsLeftTransversal (genGroup gens) (stabOfAct hact x₀) (res.2.map Prod.snd) := by
  intro res
  simp only [res, actionStabP, Prog.run_bind, run_simsReduceP, Prog.run_pure']
  set reds := tableGens (sims [] gens)
  have hreds : genGroup reds = genGroup gens := by
    simpa [run_simsReduceP] using (simsReduceP_spec O gens).1
  have hact_reds : IsLeftActionOn (genGroup reds) act := hreds.symm ▸ hact
  have hfin_reds : ∃ S : Finset α, S.card ≤ cap ∧ ∀ g ∈ genGroup reds, act g x₀ ∈ S :=
    hreds.symm ▸ hfin
  set orb := (actionOrbitBFSP act reds x₀ cap).run O
  have horb := actionOrbitBFSP_spec O hcap hact_reds hfin_reds
  obtain ⟨hnd, hlen, hval, hcov, htr⟩ := horb
  have hval' : ∀ p ∈ orb, p.2 ∈ genGroup gens ∧ act p.2 x₀ = p.1 := fun p hp =>
    ⟨hreds ▸ (hval p hp).1, (hval p hp).2⟩
  have hcov' : ∀ g ∈ genGroup gens, ∃ p ∈ orb, p.1 = act g x₀ := fun g hg =>
    hcov g (hreds.symm ▸ hg)
  have htr' : IsLeftTransversal (genGroup gens) (stabOfAct hact x₀) (orb.map Prod.snd) := by
    simpa [hreds] using htr
  set sch := actionSchreierGens act reds orb
  have hsims := simsReduceP_spec O sch
  rw [run_simsReduceP] at hsims
  -- Prove `genGroup sch = stabOfAct hact x₀` (Schreier's lemma!)
  have hsch_eq : genGroup sch = stabOfAct hact x₀ := by
    apply le_antisymm
    · rw [genGroup_le_iff]
      intro s hs
      simp only [sch, actionSchreierGens, List.mem_flatMap, List.mem_filterMap] at hs
      obtain ⟨p, hp, r, hr, hs_eq⟩ := hs
      cases hf : orb.find? fun q => decide (q.1 = act r p.1) with
      | none => rw [hf] at hs_eq; cases hs_eq
      | some q =>
        rw [hf] at hs_eq; injection hs_eq with hs_eq; subst hs_eq
        have hq := List.mem_of_find?_eq_some hf
        have hq_fst : q.1 = act r p.1 := by have := List.find?_some hf; simpa using this
        have hpA := (hval' p hp).1
        have hqA := (hval' q hq).1
        have hrA : r ∈ genGroup gens := hreds ▸ mem_genGroup_of_mem hr
        rw [normPerm_eq]
        refine ⟨(genGroup gens).mul_mem ((genGroup gens).mul_mem ((genGroup gens).inv_mem hqA) hrA) hpA, ?_⟩
        rw [hact.2 (q.2⁻¹ * r) p.2 ((genGroup gens).mul_mem ((genGroup gens).inv_mem hqA) hrA) hpA x₀,
            (hval' p hp).2, hact.2 q.2⁻¹ r ((genGroup gens).inv_mem hqA) hrA p.1, ← hq_fst,
            ← (hval' q hq).2, ← hact.2 q.2⁻¹ q.2 ((genGroup gens).inv_mem hqA) hqA x₀,
            inv_mul_cancel, hact.1]
    · -- Schreier rewriting: for every `g ∈ genGroup reds` and every `p ∈ orb`, letting `q` be the
      -- unique representative of `act g p.1`, we have `q.2⁻¹ * g * p.2 ∈ genGroup sch`.
      have hrep_of : ∀ y, (∃ g ∈ genGroup gens, act g x₀ = y) →
          ∃ q ∈ orb, q.1 = y ∧ orb.find? (fun q' => decide (q'.1 = y)) = some q := by
        rintro y ⟨g, hg, rfl⟩
        obtain ⟨q, hq, hq_eq⟩ := hcov' g hg
        cases hf : orb.find? fun q' => decide (q'.1 = act g x₀) with
        | none =>
          have := List.find?_eq_none.1 hf q hq
          simp [hq_eq] at this
        | some q' =>
          exact ⟨q', List.mem_of_find?_eq_some hf, by have := List.find?_some hf; simpa using this, rfl⟩
      have hsch_mem : ∀ (g : Perm (Fin n)) (hg : g ∈ genGroup reds) (p : α × Perm (Fin n))
          (_ : p ∈ orb) (q : α × Perm (Fin n)) (_ : q ∈ orb),
          q.1 = act g p.1 → q.2⁻¹ * g * p.2 ∈ genGroup sch := by
        intro g hg
        unfold genGroup at hg
        induction hg using Subgroup.closure_induction with
        | mem r hr =>
          intro p hp q hq hq_eq
          have hq_ex := hrep_of (act r p.1) ⟨r * p.2,
            (genGroup gens).mul_mem (hreds ▸ mem_genGroup_of_mem hr) (hval' p hp).1,
            by rw [hact.2 _ _ (hreds ▸ mem_genGroup_of_mem hr) (hval' p hp).1, (hval' p hp).2]⟩
          obtain ⟨q', hq', hq'_eq, hf⟩ := hq_ex
          have hqq' : q = q' := by
            obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.1 hq
            obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.1 hq'
            have hidx : (⟨i₁, by simpa using hi₁⟩ : Fin (orb.map Prod.fst).length) =
                ⟨i₂, by simpa using hi₂⟩ :=
              (List.nodup_iff_injective_getElem.1 hnd) (by simpa using hq_eq.trans hq'_eq.symm)
            have : i₁ = i₂ := congrArg Fin.val hidx; subst this; rfl
          subst hqq'
          have hmem : normPerm (q.2⁻¹ * r * p.2) ∈ sch := by
            simp only [sch, actionSchreierGens, List.mem_flatMap, List.mem_filterMap]
            exact ⟨p, hp, r, hr, by rw [hf]⟩
          simpa [normPerm_eq] using mem_genGroup_of_mem hmem
        | one =>
          intro p hp q hq hq_eq
          rw [hact.1] at hq_eq
          have hqp : q = p := by
            obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.1 hq
            obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.1 hp
            have hidx : (⟨i₁, by simpa using hi₁⟩ : Fin (orb.map Prod.fst).length) =
                ⟨i₂, by simpa using hi₂⟩ :=
              (List.nodup_iff_injective_getElem.1 hnd) (by simpa using hq_eq)
            have : i₁ = i₂ := congrArg Fin.val hidx; subst this; rfl
          subst hqp; simp [(genGroup sch).one_mem]
        | mul a b ha hb iha ihb =>
          intro p hp q hq hq_eq
          have ha' : a ∈ genGroup gens := hreds ▸ ha
          have hb' : b ∈ genGroup gens := hreds ▸ hb
          obtain ⟨m, hm, hm_eq⟩ := hcov' (b * p.2) ((genGroup gens).mul_mem hb' (hval' p hp).1)
          rw [hact.2 b p.2 hb' (hval' p hp).1, (hval' p hp).2] at hm_eq
          have h1 := ihb p hp m hm hm_eq
          have hq_eq' : q.1 = act a m.1 := by
            rw [hq_eq, hm_eq, hact.2 a b ha' hb']
          have h2 := iha m hm q hq hq_eq'
          have hmul : q.2⁻¹ * (a * b) * p.2 = (q.2⁻¹ * a * m.2) * (m.2⁻¹ * b * p.2) := by group
          rw [hmul]
          exact (genGroup sch).mul_mem h2 h1
        | inv r hr ih =>
          intro p hp q hq hq_eq
          have hr' : r ∈ genGroup gens := hreds ▸ hr
          have hp_eq : p.1 = act r q.1 := by
            rw [hq_eq, ← hact.2 r r⁻¹ hr' ((genGroup gens).inv_mem hr'), mul_inv_cancel, hact.1]
          have hinv : p.2⁻¹ * r * q.2 ∈ genGroup sch := ih q hq p hp hp_eq
          have heq : q.2⁻¹ * r⁻¹ * p.2 = (p.2⁻¹ * r * q.2)⁻¹ := by group
          rw [heq]
          exact (genGroup sch).inv_mem hinv
      intro g ⟨hgA, hgfix⟩
      obtain ⟨p₀, hp₀, hp₀_eq⟩ := hcov' 1 (genGroup gens).one_mem
      rw [hact.1] at hp₀_eq
      have hp₀_val := (hval' p₀ hp₀)
      have hstab0 : p₀.2⁻¹ * g * p₀.2 ∈ genGroup sch :=
        hsch_mem g (hreds.symm ▸ hgA) p₀ hp₀ p₀ hp₀ (by rw [hp₀_eq, hgfix])
      -- Also `p₀.2 ∈ stabOfAct`! Since `(x₀, 1) ∈ orb` and keys are nodup, `p₀ = (x₀, 1)`!
      have hx0_mem : (x₀, (1 : Perm (Fin n))) ∈ orb := by
        -- Prove directly from `actionOrbitBFSP` start state `(x₀, 1)`
        have hstart : (x₀, (1 : Perm (Fin n))) ∈ (actionOrbitBFSP act reds x₀ cap).run O := by
          -- Every `actionOrbitExpand` preserves `(x₀, 1)`
          simp only [actionOrbitBFSP, Prog.run_bind, run_simsReduceP, Prog.run_pure']
          set r2 := tableGens (sims [] reds)
          have hr2 : genGroup r2 = genGroup reds := by
            simpa [run_simsReduceP] using (simsReduceP_spec O reds).1
          have hiter_mem : ∀ (k : ℕ) (cur : List (α × Perm (Fin n))),
              OrbitInv (genGroup reds) act x₀ cap cur →
              (x₀, 1) ∈ actionOrbitIter act (r2 ++ r2.map fun g => normPerm g⁻¹) cap k cur := by
            intro k; induction k with
            | zero => intro cur hcur; exact hcur.2.2.2
            | succ k ih =>
              intro cur hcur; simp only [actionOrbitIter]
              have hsm : ∀ g ∈ r2 ++ r2.map fun g => normPerm g⁻¹, g ∈ genGroup reds := by
                intro g hg; rcases List.mem_append.1 hg with hg | hg
                · exact hr2 ▸ mem_genGroup_of_mem hg
                · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hg
                  rw [normPerm_eq]; exact (genGroup reds).inv_mem (hr2 ▸ mem_genGroup_of_mem hr)
              obtain ⟨h1, -, -, -⟩ := actionOrbitExpand_spec hact_reds hsm x₀ cap hcur
              split_ifs; · exact hcur.2.2.2
              · exact ih _ h1
          exact hiter_mem cap [(x₀, 1)] ⟨List.nodup_singleton _, by simpa using hcap,
            fun p hp => by simp at hp; subst hp; exact ⟨(genGroup reds).one_mem, hact_reds.1 x₀⟩, by simp⟩
        exact hstart
      have hp0_eq_one : p₀ = (x₀, 1) := by
        obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.1 hp₀
        obtain ⟨i₂, hi₂, h2⟩ := List.mem_iff_getElem.1 hx0_mem
        have hidx : (⟨i₁, by simpa using hi₁⟩ : Fin (orb.map Prod.fst).length) =
            ⟨i₂, by simpa using hi₂⟩ :=
          (List.nodup_iff_injective_getElem.1 hnd) (by
            simp only [List.getElem_map]
            change orb[i₁].1 = orb[i₂].1
            rw [hp₀_eq, h2])
        have : i₁ = i₂ := congrArg Fin.val hidx; subst this; exact h2
      rw [hp0_eq_one] at hstab0
      simpa using hstab0
  exact ⟨hsims.1.trans hsch_eq, hsims.2, hnd, hlen, hval', hcov', htr'⟩

/-- Polynomial cost of `actionOrbitBFSP` in `(cap, n, |gens|)`. -/
theorem cost_actionOrbitBFSP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) {α : Type} [DecidableEq α] (act : Perm (Fin n) → α → α)
      (gens : List (Perm (Fin n))) (x₀ : α) (cap : ℕ),
      (actionOrbitBFSP act gens x₀ cap).cost O ≤ K * (cap + n + gens.length + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨Kr, hKr⟩ := cost_simsReduceP hO
  let G : ℕ → ℕ := fun X =>
    Kr * (X + 2) ^ Kr + ((X + 1) * (X + 1) * (2 * (X * X) + 1) * (X + 1) + 1) * (K₀ * 3 ^ K₀)
  have hG : PolyB G :=
    polyB_add (polyB_mul (polyB_const Kr) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Kr))
      (polyB_mul (polyB_add (polyB_mul (polyB_mul (polyB_mul (polyB_add polyB_id (polyB_const 1))
        (polyB_add polyB_id (polyB_const 1))) (polyB_add (polyB_mul (polyB_const 2) (polyB_mul polyB_id polyB_id))
        (polyB_const 1))) (polyB_add polyB_id (polyB_const 1))) (polyB_const 1)) (polyB_const (K₀ * 3 ^ K₀)))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun n _ _ act gens x₀ cap => ?_⟩
  set X := cap + n + gens.length
  have hKX := hK X
  simp only [actionOrbitBFSP, Prog.cost_bind, run_simsReduceP, Prog.cost_pure', add_zero]
  have hc1 : (simsReduceP gens).cost O ≤ Kr * (X + 2) ^ Kr :=
    (hKr n gens).trans (Nat.mul_le_mul_left Kr (Nat.pow_le_pow_left (by omega) Kr))
  have hrlen : (tableGens (sims [] gens)).length ≤ X * X := by
    have h := (simsReduceP_spec O gens).2
    rw [run_simsReduceP] at h
    exact h.trans (Nat.mul_le_mul (by omega) (by omega))
  have hc2 : (stepsLinP ((cap + 1) * (cap + 1) *
      ((tableGens (sims [] gens) ++ (tableGens (sims [] gens)).map fun g => normPerm g⁻¹).length + 1) *
      (n + 1) + 1)).cost O ≤
      ((X + 1) * (X + 1) * (2 * (X * X) + 1) * (X + 1) + 1) * (K₀ * 3 ^ K₀) := by
    refine (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ ?_)
    have hsyms : (tableGens (sims [] gens) ++ (tableGens (sims [] gens)).map fun g => normPerm g⁻¹).length ≤
        2 * (X * X) := by simp; omega
    have h1 := Nat.mul_le_mul (by omega : cap + 1 ≤ X + 1) (by omega : cap + 1 ≤ X + 1)
    have h2 := Nat.mul_le_mul h1
      (by omega : (tableGens (sims [] gens) ++ (tableGens (sims [] gens)).map fun g => normPerm g⁻¹).length + 1 ≤
        2 * (X * X) + 1)
    have h3 := Nat.mul_le_mul h2 (by omega : n + 1 ≤ X + 1)
    omega
  refine (Nat.add_le_add hc1 hc2).trans hKX

/-- Polynomial cost of `actionStabP` in `(cap, n, |gens|)`. -/
theorem cost_actionStabP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) {α : Type} [DecidableEq α] (act : Perm (Fin n) → α → α)
      (gens : List (Perm (Fin n))) (x₀ : α) (cap : ℕ),
      (actionStabP act gens x₀ cap).cost O ≤ K * (cap + n + gens.length + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨Kr, hKr⟩ := cost_simsReduceP hO
  obtain ⟨Ko, hKo⟩ := cost_actionOrbitBFSP hO
  let G : ℕ → ℕ := fun X =>
    Kr * (X + 2) ^ Kr +
    Ko * (X + X * X + 2) ^ Ko +
    ((X + 1) * (X * X + 1) * (X + 1) + 1) * (K₀ * 3 ^ K₀) +
    Kr * (X + (X + 1) * (X * X) + 2) ^ Kr
  have hG : PolyB G := by
    refine polyB_add (polyB_add (polyB_add
      (polyB_mul (polyB_const Kr) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Kr))
      (polyB_mul (polyB_const Ko) (polyB_pow (polyB_add (polyB_add polyB_id (polyB_mul polyB_id polyB_id)) (polyB_const 2)) Ko)))
      (polyB_mul (polyB_add (polyB_mul (polyB_mul (polyB_add polyB_id (polyB_const 1))
        (polyB_add (polyB_mul polyB_id polyB_id) (polyB_const 1))) (polyB_add polyB_id (polyB_const 1)))
        (polyB_const 1)) (polyB_const (K₀ * 3 ^ K₀))))
      (polyB_mul (polyB_const Kr) (polyB_pow (polyB_add (polyB_add polyB_id
        (polyB_mul (polyB_add polyB_id (polyB_const 1)) (polyB_mul polyB_id polyB_id))) (polyB_const 2)) Kr))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun n α _ act gens x₀ cap => ?_⟩
  set X := cap + n + gens.length
  have hKX := hK X
  simp only [actionStabP, Prog.cost_bind, run_simsReduceP, Prog.cost_pure', add_zero]
  set reds := tableGens (sims [] gens)
  have hrlen : reds.length ≤ n * n := by
    simpa [reds, run_simsReduceP] using (simsReduceP_spec O gens).2
  have hrX : reds.length ≤ X * X := hrlen.trans (Nat.mul_le_mul (by omega) (by omega))
  set orb := (actionOrbitBFSP act reds x₀ cap).run O
  have horb_len : orb.length ≤ cap + 1 := by
    -- Unconditional upper bound: `actionOrbitExpand` never grows past `cap` (starting from length `1`)
    have hexp : ∀ (syms : List (Perm (Fin n))) (l : List (α × Perm (Fin n))),
        l.length ≤ max cap 1 → (actionOrbitExpand act syms cap l).length ≤ max cap 1 := by
      intro syms l hl
      have hstep : ∀ (ps : List (α × Perm (Fin n))) (acc : List (α × Perm (Fin n))),
          acc.length ≤ max cap 1 →
          (ps.foldl (fun acc p => syms.foldl (fun acc' g =>
            let y := act g p.1
            if acc'.length < cap && !(acc'.any fun q => decide (q.1 = y)) then
              acc' ++ [(y, normPerm (g * p.2))]
            else acc') acc) acc).length ≤ max cap 1 := by
        intro ps; induction ps with
        | nil => intro acc ha; exact ha
        | cons p tl ih =>
          intro acc ha; simp only [List.foldl_cons]
          refine ih _ ?_
          have hgs : ∀ (gs : List (Perm (Fin n))) (a : List (α × Perm (Fin n))),
              a.length ≤ max cap 1 →
              (gs.foldl (fun acc' g =>
                let y := act g p.1
                if acc'.length < cap && !(acc'.any fun q => decide (q.1 = y)) then
                  acc' ++ [(y, normPerm (g * p.2))]
                else acc') a).length ≤ max cap 1 := by
            intro gs; induction gs with
            | nil => intro a ha'; exact ha'
            | cons g tlg ihg =>
              intro a ha'; simp only [List.foldl_cons]
              split_ifs with hc
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                exact ihg _ (by simp; omega)
              · exact ihg _ ha'
          exact hgs syms acc ha
      exact hstep l l hl
    have hiter : ∀ (syms : List (Perm (Fin n))) (k : ℕ) (l : List (α × Perm (Fin n))),
        l.length ≤ max cap 1 → (actionOrbitIter act syms cap k l).length ≤ max cap 1 := by
      intro syms k; induction k with
      | zero => intro l hl; exact hl
      | succ k ih =>
        intro l hl; simp only [actionOrbitIter]
        split_ifs; · exact hl
        · exact ih _ (hexp syms l hl)
    have h1 := hiter (tableGens (sims [] reds) ++ (tableGens (sims [] reds)).map fun g => normPerm g⁻¹)
      cap [(x₀, 1)] (by simp)
    simpa [orb, actionOrbitBFSP, Prog.run_bind, run_simsReduceP, Prog.run_pure'] using
      h1.trans (by omega : max cap 1 ≤ cap + 1)
  have hsch_len : (actionSchreierGens act reds orb).length ≤ (X + 1) * (X * X) := by
    have hgen : ∀ (ps full : List (α × Perm (Fin n))),
        (ps.flatMap fun p => reds.filterMap fun g =>
          match full.find? fun q => decide (q.1 = act g p.1) with
          | none => none
          | some q => some (normPerm (q.2⁻¹ * g * p.2))).length ≤ ps.length * reds.length := by
      intro ps full
      induction ps with
      | nil => simp
      | cons p tl ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have hf := List.length_filterMap_le (fun g =>
          match full.find? fun q => decide (q.1 = act g p.1) with
          | none => none | some q => some (normPerm (q.2⁻¹ * g * p.2))) reds
        omega
    exact (hgen orb orb).trans (Nat.mul_le_mul (by omega) hrX)
  have hc1 : (simsReduceP gens).cost O ≤ Kr * (X + 2) ^ Kr :=
    (hKr n gens).trans (Nat.mul_le_mul_left Kr (Nat.pow_le_pow_left (by omega) Kr))
  have hc2 : (actionOrbitBFSP act reds x₀ cap).cost O ≤ Ko * (X + X * X + 2) ^ Ko :=
    (hKo n act reds x₀ cap).trans (Nat.mul_le_mul_left Ko (Nat.pow_le_pow_left (by omega) Ko))
  have hc3 : (stepsLinP (orb.length * (reds.length + 1) * (n + 1) + 1)).cost O ≤
      ((X + 1) * (X * X + 1) * (X + 1) + 1) * (K₀ * 3 ^ K₀) := by
    refine (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ ?_)
    have h1 := Nat.mul_le_mul (by omega : orb.length ≤ X + 1) (by omega : reds.length + 1 ≤ X * X + 1)
    have h2 := Nat.mul_le_mul h1 (by omega : n + 1 ≤ X + 1)
    omega
  have hc4 : (simsReduceP (actionSchreierGens act reds orb)).cost O ≤
      Kr * (X + (X + 1) * (X * X) + 2) ^ Kr :=
    (hKr n _).trans (Nat.mul_le_mul_left Kr (Nat.pow_le_pow_left (by omega) Kr))
  refine le_trans ?_ hKX
  simp only [G]; omega

end BSGSSpec

/-! ## 3. Left-action verification for the 4 specializations -/

section SpecializationSpecs

theorem isLeftAction_topPerm {n : ℕ} {cs : List (RootTree n)} (hV : (RootTree.node cs).Valid)
    {A : Subgroup (Perm (Fin n))} (hA : InAutTree A (.node cs)) :
    IsLeftActionOn A (fun g (i : Fin cs.length) => topPermOfTree cs g i) := by
  refine ⟨fun i => ?_, fun g₁ g₂ h1 h2 i => ?_⟩
  · have h1 := (topHom hV).map_one
    exact congrArg (fun σ : Perm (Fin cs.length) => σ i) h1
  · have hm := (topHom hV).map_mul ⟨g₁, hA h1⟩ ⟨g₂, hA h2⟩
    exact congrArg (fun σ : Perm (Fin cs.length) => σ i) hm

theorem isLeftAction_topList {n : ℕ} {cs : List (RootTree n)} (hV : (RootTree.node cs).Valid)
    {A : Subgroup (Perm (Fin n))} (hA : InAutTree A (.node cs)) :
    IsLeftActionOn A (fun g (l : List (Fin cs.length)) => l.map (topPermOfTree cs g)) := by
  have htop := isLeftAction_topPerm hV hA
  refine ⟨fun l => ?_, fun g₁ g₂ h1 h2 l => ?_⟩
  · dsimp only
    exact List.map_id'' (fun i => htop.1 i) l
  · dsimp only
    rw [List.map_map]; exact List.map_congr_left fun i _ => htop.2 g₁ g₂ h1 h2 i

theorem isLeftAction_topSign {n : ℕ} {cs : List (RootTree n)} (hV : (RootTree.node cs).Valid)
    {A : Subgroup (Perm (Fin n))} (hA : InAutTree A (.node cs)) :
    IsLeftActionOn A (fun g (b : Bool) =>
      if Equiv.Perm.sign (topPermOfTree cs g) = -1 then !b else b) := by
  refine ⟨fun b => ?_, fun g₁ g₂ h1 h2 b => ?_⟩
  · have h1 : topPermOfTree cs 1 = 1 := (topHom hV).map_one
    simp [h1]
  · dsimp only
    have hm : topPermOfTree cs (g₁ * g₂) = topPermOfTree cs g₁ * topPermOfTree cs g₂ :=
      (topHom hV).map_mul ⟨g₁, hA h1⟩ ⟨g₂, hA h2⟩
    rw [hm, map_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (topPermOfTree cs g₁)) with hs1 | hs1 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign (topPermOfTree cs g₂)) with hs2 | hs2 <;>
      simp [hs1, hs2]

/-- Correctness of `cosetActionIdx`: when `u0Chain` decides membership in `U₀ ≤ H₁` and
`u0Cosets` is an exact left transversal of `U₀` in `H₁`, `cosetActionIdx` gives the exact left
coset permutation `h * t_i ∈ t_j * U₀`. -/
theorem cosetActionIdx_spec {n : ℕ} {H₁ U₀ : Subgroup (Perm (Fin n))}
    {u0Chain : StabChain n} (hch : ∀ g, memChain u0Chain g = true ↔ g ∈ U₀)
    {u0Cosets : List (Perm (Fin n))} (htr : IsLeftTransversal H₁ U₀ u0Cosets)
    {h : Perm (Fin n)} (hh : h ∈ H₁) (i : Fin u0Cosets.length) :
    (u0Cosets[cosetActionIdx u0Chain u0Cosets h i])⁻¹ * (h * u0Cosets[i]) ∈ U₀ := by
  obtain ⟨hH1, -, -, hcov⟩ := htr
  have hmem : h * u0Cosets[i] ∈ H₁ := H₁.mul_mem hh (hH1 _ (List.getElem_mem _))
  obtain ⟨t, ht_mem, htU⟩ := hcov (h * u0Cosets[i]) hmem
  obtain ⟨j₀, hj₀, rfl⟩ := List.mem_iff_getElem.1 ht_mem
  cases hf : (List.finRange u0Cosets.length).find? fun j =>
      memChain u0Chain (normPerm (u0Cosets[j]⁻¹ * h * u0Cosets[i])) with
  | none =>
    have hnone := List.find?_eq_none.1 hf ⟨j₀, hj₀⟩ (List.mem_finRange _)
    have htrue : memChain u0Chain (normPerm (u0Cosets[j₀]⁻¹ * h * u0Cosets[i])) = true := by
      rw [hch, normPerm_eq, mul_assoc]; exact htU
    exact absurd htrue hnone
  | some j =>
    have hj := List.find?_some hf
    rw [hch, normPerm_eq, mul_assoc] at hj
    have hidx : cosetActionIdx u0Chain u0Cosets h i = j := by
      unfold cosetActionIdx; dsimp only; rw [hf]; rfl
    rw [show u0Cosets[cosetActionIdx u0Chain u0Cosets h i] = u0Cosets[j] from
      congrArg (fun k : Fin u0Cosets.length => u0Cosets[k]) hidx]
    exact hj

/-- `transSelectAct` is a genuine left action of `A` on length-`d` lists of coset indices! -/
theorem isLeftAction_transSelectAct {n : ℕ} {cs : List (RootTree n)} (hV : (RootTree.node cs).Valid)
    {A U₀ : Subgroup (Perm (Fin n))} (hA : InAutTree A (.node cs))
    (h0 : 0 < cs.length)
    (blockReps : Fin cs.length → Perm (Fin n))
    (hRepsA : ∀ j, blockReps j ∈ A)
    (hRepsMap : ∀ j, topPermOfTree cs (blockReps j) ⟨0, h0⟩ = j)
    {u0Chain : StabChain n} (hch : ∀ g, memChain u0Chain g = true ↔ g ∈ U₀)
    {u0Cosets : List (Perm (Fin n))}
    (htr : IsLeftTransversal (A ⊓ autTree cs[0]) U₀ u0Cosets)
    (_hU0_le : U₀ ≤ A ⊓ autTree cs[0]) :
    let H₁ := A ⊓ autTree cs[0]
    (∀ g ∈ A, ∀ j : Fin cs.length,
      (blockReps (topPermOfTree cs g j))⁻¹ * g * blockReps j ∈ H₁) ∧
    IsLeftActionOn A (transSelectAct cs blockReps u0Chain u0Cosets) := by
  intro H₁
  have hm : 0 < u0Cosets.length := by
    obtain ⟨t, ht, -⟩ := htr.2.2.2 1 H₁.one_mem
    exact List.length_pos_of_mem ht
  have hconj_in : ∀ g ∈ A, ∀ j : Fin cs.length,
      (blockReps (topPermOfTree cs g j))⁻¹ * g * blockReps j ∈ H₁ := by
    intro g hg j
    have hg_top := (topHom hV).map_mul
    have hmemA : (blockReps (topPermOfTree cs g j))⁻¹ * g * blockReps j ∈ A :=
      A.mul_mem (A.mul_mem (A.inv_mem (hRepsA _)) hg) (hRepsA j)
    refine ⟨hmemA, ?_⟩
    have hfix0 : topPermOfTree cs ((blockReps (topPermOfTree cs g j))⁻¹ * g * blockReps j) ⟨0, h0⟩ =
        ⟨0, h0⟩ := by
      have hm1 : topPermOfTree cs ((blockReps (topPermOfTree cs g j))⁻¹ * g * blockReps j) =
          (topPermOfTree cs (blockReps (topPermOfTree cs g j)))⁻¹ *
          topPermOfTree cs g * topPermOfTree cs (blockReps j) := by
        have h1 : topPermOfTree cs (((blockReps (topPermOfTree cs g j))⁻¹ * g) * blockReps j) =
            topPermOfTree cs ((blockReps (topPermOfTree cs g j))⁻¹ * g) * topPermOfTree cs (blockReps j) :=
          (topHom hV).map_mul ⟨(blockReps (topPermOfTree cs g j))⁻¹ * g,
            hA (A.mul_mem (A.inv_mem (hRepsA _)) hg)⟩ ⟨blockReps j, hA (hRepsA j)⟩
        have h2 : topPermOfTree cs ((blockReps (topPermOfTree cs g j))⁻¹ * g) =
            topPermOfTree cs (blockReps (topPermOfTree cs g j))⁻¹ * topPermOfTree cs g :=
          (topHom hV).map_mul ⟨(blockReps (topPermOfTree cs g j))⁻¹,
            hA (A.inv_mem (hRepsA _))⟩ ⟨g, hA hg⟩
        have h3 : topPermOfTree cs (blockReps (topPermOfTree cs g j))⁻¹ =
            (topPermOfTree cs (blockReps (topPermOfTree cs g j)))⁻¹ :=
          (topHom hV).map_inv ⟨blockReps (topPermOfTree cs g j), hA (hRepsA _)⟩
        rw [h1, h2, h3]
      rw [hm1, Perm.mul_apply, Perm.mul_apply, hRepsMap j]
      exact (Equiv.symm_apply_eq _).2 (hRepsMap _).symm
    have hsp := topPermOfTree_spec hV (hA hmemA) ⟨0, h0⟩
    have hcs : cs[topPermOfTree cs ((blockReps (topPermOfTree cs g j))⁻¹ * g * blockReps j) ⟨0, h0⟩] =
        cs[0] := congrArg (fun idx : Fin cs.length => cs[idx]) hfix0
    change TreeMapsTo ((blockReps (topPermOfTree cs g j))⁻¹ * g * blockReps j) cs[0] cs[0]
    exact hcs ▸ hsp
  have hcoset_uniq : ∀ (h : Perm (Fin n)) (_ : h ∈ H₁) (i j : Fin u0Cosets.length),
      (u0Cosets[j])⁻¹ * (h * u0Cosets[i]) ∈ U₀ → cosetActionIdx u0Chain u0Cosets h i = j := by
    intro h hh i j hjU
    have hspec := cosetActionIdx_spec hch htr hh i
    have hmul_mem : (u0Cosets[cosetActionIdx u0Chain u0Cosets h i])⁻¹ * u0Cosets[j] ∈ U₀ := by
      have : (u0Cosets[cosetActionIdx u0Chain u0Cosets h i])⁻¹ * u0Cosets[j] =
          ((u0Cosets[cosetActionIdx u0Chain u0Cosets h i])⁻¹ * (h * u0Cosets[i])) *
          ((u0Cosets[j])⁻¹ * (h * u0Cosets[i]))⁻¹ := by group
      rw [this]; exact U₀.mul_mem hspec (U₀.inv_mem hjU)
    have hdisj := htr.2.2.1 (u0Cosets[cosetActionIdx u0Chain u0Cosets h i]) (List.getElem_mem _)
      (u0Cosets[j]) (List.getElem_mem _) hmul_mem
    exact (List.nodup_iff_injective_getElem.1 htr.2.1) hdisj
  refine ⟨hconj_in, fun f => ?_, fun g₁ g₂ hg₁ hg₂ f => ?_⟩
  · -- Identity action `transSelectAct 1 f = f`
    by_cases hflen : f.length = cs.length
    · apply List.ext_getElem
      · simp [transSelectAct, hm, hflen]
      · intro k hk1 hk2
        simp only [transSelectAct, hm, hflen, ↓reduceDIte, ↓reduceIte, List.getElem_map,
          List.getElem_finRange]
        have h1 : topPermOfTree cs 1 = 1 := (topHom hV).map_one
        simp only [h1, inv_one, Perm.one_apply, mul_one, inv_mul_cancel, normPerm_eq]
        rw [List.getD_eq_getElem f _ (by omega)]
        exact hcoset_uniq 1 H₁.one_mem _ _ (by simp [U₀.one_mem])
    · simp [transSelectAct, hm, hflen]
  · -- Composition `transSelectAct (g₁ * g₂) f = transSelectAct g₁ (transSelectAct g₂ f)`
    by_cases hflen : f.length = cs.length
    · have hmul_top : topPermOfTree cs (g₁ * g₂) = topPermOfTree cs g₁ * topPermOfTree cs g₂ :=
        (topHom hV).map_mul ⟨g₁, hA hg₁⟩ ⟨g₂, hA hg₂⟩
      apply List.ext_getElem
      · simp [transSelectAct, hm, hflen]
      · intro k hk1 hk2
        simp only [transSelectAct, hm, hflen, List.length_map, List.length_finRange,
          ↓reduceDIte, ↓reduceIte, List.getElem_map, List.getElem_finRange]
        let j' : Fin cs.length := ⟨k, by simpa [transSelectAct, hm, hflen] using hk1⟩
        let j₂ : Fin cs.length := (topPermOfTree cs g₁)⁻¹ j'
        let j₁ : Fin cs.length := (topPermOfTree cs g₂)⁻¹ j₂
        have hj12 : (topPermOfTree cs (g₁ * g₂))⁻¹ j' = j₁ := by
          rw [hmul_top, mul_inv_rev, Perm.mul_apply]
        have hget2 : (List.map (fun j' =>
            cosetActionIdx u0Chain u0Cosets (normPerm ((blockReps j')⁻¹ * g₂ * blockReps ((topPermOfTree cs g₂)⁻¹ j')))
              (f.getD ((topPermOfTree cs g₂)⁻¹ j').1 ⟨0, hm⟩)) (List.finRange cs.length)).getD j₂.1 ⟨0, hm⟩ =
            cosetActionIdx u0Chain u0Cosets (normPerm ((blockReps j₂)⁻¹ * g₂ * blockReps j₁))
              (f.getD j₁.1 ⟨0, hm⟩) := by
          rw [List.getD_eq_getElem _ _ (by simp [j₂.isLt]), List.getElem_map, List.getElem_finRange]
          rfl
        change cosetActionIdx u0Chain u0Cosets
            (normPerm ((blockReps j')⁻¹ * (g₁ * g₂) * blockReps ((topPermOfTree cs (g₁ * g₂))⁻¹ j')))
            (f.getD ((topPermOfTree cs (g₁ * g₂))⁻¹ j').1 ⟨0, hm⟩) =
          cosetActionIdx u0Chain u0Cosets (normPerm ((blockReps j')⁻¹ * g₁ * blockReps j₂))
            ((List.map (fun j' =>
              cosetActionIdx u0Chain u0Cosets (normPerm ((blockReps j')⁻¹ * g₂ * blockReps ((topPermOfTree cs g₂)⁻¹ j')))
                (f.getD ((topPermOfTree cs g₂)⁻¹ j').1 ⟨0, hm⟩)) (List.finRange cs.length)).getD j₂.1 ⟨0, hm⟩)
        rw [hj12, hget2, normPerm_eq, normPerm_eq, normPerm_eq]
        have h2_mem : (blockReps j₂)⁻¹ * g₂ * blockReps j₁ ∈ H₁ := by
          have := hconj_in g₂ hg₂ j₁
          have htop2 : topPermOfTree cs g₂ j₁ = j₂ := Equiv.apply_symm_apply _ j₂
          rwa [htop2] at this
        have h1_mem : (blockReps j')⁻¹ * g₁ * blockReps j₂ ∈ H₁ := by
          have := hconj_in g₁ hg₁ j₂
          have htop1 : topPermOfTree cs g₁ j₂ = j' := Equiv.apply_symm_apply _ j'
          rwa [htop1] at this
        have h12_mem : (blockReps j')⁻¹ * (g₁ * g₂) * blockReps j₁ ∈ H₁ := by
          have heq : (blockReps j')⁻¹ * (g₁ * g₂) * blockReps j₁ =
              ((blockReps j')⁻¹ * g₁ * blockReps j₂) * ((blockReps j₂)⁻¹ * g₂ * blockReps j₁) := by group
          rw [heq]; exact H₁.mul_mem h1_mem h2_mem
        set i₀ := f.getD j₁.1 ⟨0, hm⟩
        set i₂ := cosetActionIdx u0Chain u0Cosets ((blockReps j₂)⁻¹ * g₂ * blockReps j₁) i₀
        set i₁ := cosetActionIdx u0Chain u0Cosets ((blockReps j')⁻¹ * g₁ * blockReps j₂) i₂
        have hs2 := cosetActionIdx_spec hch htr h2_mem i₀
        have hs1 := cosetActionIdx_spec hch htr h1_mem i₂
        refine hcoset_uniq _ h12_mem i₀ i₁ ?_
        have hid : (u0Cosets[i₁])⁻¹ * (((blockReps j')⁻¹ * (g₁ * g₂) * blockReps j₁) * u0Cosets[i₀]) =
            ((u0Cosets[i₁])⁻¹ * (((blockReps j')⁻¹ * g₁ * blockReps j₂) * u0Cosets[i₂])) *
            ((u0Cosets[i₂])⁻¹ * (((blockReps j₂)⁻¹ * g₂ * blockReps j₁) * u0Cosets[i₀])) := by group
        rw [hid]
        exact U₀.mul_mem hs1 hs2
    · simp [transSelectAct, hm, hflen]

end SpecializationSpecs

end GaloisGroups.E2E.Primitive
