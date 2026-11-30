import Mathlib
import GaloisGroups.E2E.CameronGalois.BranchComplete
import GaloisGroups.E2E.CameronGalois.StructCost

/-!
# The cost of Algorithm 3.7 (Theorem 3.8, cost)

* `cost_firstSomeM_le_of_pairwise`: a search over a list sorted by `R` that succeeds at `x` costs at
  most `|l|` times the largest cost of the items `y` with `y = x` or `R y x`.
* `cost_structList_le`: the `n(n-1)` factorization queries cost at most `n² · K₀ (n² + 3)^{K₀}`.
* `cost_cameronProg`: the cost splits into the orbit call, the factorization queries and the
  search over the sorted structures.
* `sortByR_pairwise`, `mem_sortByR`: the sorted list is sorted by `r`, and its members satisfy the
  conclusions of `structOfC_sound`.
-/

namespace GaloisGroups

open Polynomial Equiv E2E

theorem cost_firstSomeM_le_of_pairwise {α β : Type} (O : GOracle) (g : α → GProg (Option β))
    {R : α → α → Prop} {l : List α} (hl : l.Pairwise R) {x : α} (hx : x ∈ l) {b : β}
    (hb : (g x).run O = some b) {c : ℕ} (hc : ∀ y ∈ l, (y = x ∨ R y x) → (g y).cost O ≤ c) :
    (firstSomeM g l).cost O ≤ l.length * c := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rw [List.pairwise_cons] at hl
    simp only [firstSomeM, Prog.cost_bind, List.length_cons, Nat.succ_mul]
    rcases List.mem_cons.1 hx with rfl | hx'
    · have := hc x List.mem_cons_self (Or.inl rfl)
      rw [hb]
      simp only [Prog.cost_pure']
      omega
    · have hy := hc y List.mem_cons_self (Or.inr (hl.1 x hx'))
      cases h : (g y).run O with
      | some b' => simp only [Prog.cost_pure']; omega
      | none =>
        simp only
        have := ih hl.2 hx' fun z hz hzx => hc z (List.mem_cons_of_mem y hz) hzx
        omega

variable {n : ℕ}

theorem cost_structList_le {O : GOracle} {K0 : ℕ} (h0 : ∀ q, O.cost q ≤ K0 * (q.size + 2) ^ K0)
    (orb : List (List (Fin 2 ↪ Fin n))) :
    (structList orb).cost O ≤ n * n * cbd K0 (n * n + 1) := by
  unfold structList
  rw [Prog.cost_map]
  refine (Prog.cost_mapM_le (c := cbd K0 (n * n + 1)) O _ _ fun x _ => ?_).trans
    (Nat.mul_le_mul_right _ (length_pairList_le n))
  simp only [repStruct, Prog.cost_bind, cost_askFHS, Prog.cost_pure', add_zero]
  exact h0 _

theorem cost_cameronProg (O : GOracle) (progT : TupProg) (progR : ResProg) (progL : LanProg)
    (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    (cameronProg progT progR progL f a).cost O = (progT f a 2).cost O +
      ((structList ((progT f a 2).run O)).cost O +
        (firstSomeM (fun p => structProg (f := f) p.2 progT progR progL a)
          (sortByR ((structList ((progT f a 2).run O)).run O))).cost O) := by
  simp [cameronProg, Prog.cost_bind]

theorem sortByR_pairwise {orb : List (List (Fin 2 ↪ Fin n))}
    (L : List (Σ x : Fin 2 ↪ Fin n, ProductStructure (orbitGraphData orb x).toGraph)) :
    (sortByR L).Pairwise fun p q => p.2.r ≤ q.2.r := by
  have := List.pairwise_mergeSort (le := fun p q :
      (Σ x : Fin 2 ↪ Fin n, ProductStructure (orbitGraphData orb x).toGraph) => decide (p.2.r ≤ q.2.r))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) L
  exact this.imp fun h => by simpa using h

theorem mem_sortByR {O : GOracle} {orb : List (List (Fin 2 ↪ Fin n))}
    {p : Σ x : Fin 2 ↪ Fin n, ProductStructure (orbitGraphData orb x).toGraph}
    (hp : p ∈ sortByR ((structList orb).run O)) :
    2 * p.2.k < p.2.m ∧ 1 ≤ p.2.k ∧ 5 ≤ p.2.m ∧ (p.2.k, p.2.r) ≠ (1, 1) ∧ 0 < p.2.r := by
  rw [sortByR, List.mem_mergeSort] at hp
  exact structOfC_sound (mem_structList hp)

theorem length_sortByR_le (O : GOracle) (orb : List (List (Fin 2 ↪ Fin n))) :
    (sortByR ((structList orb).run O)).length ≤ n * n := by
  rw [sortByR, List.length_mergeSort]
  exact length_structList_le O orb

end GaloisGroups
