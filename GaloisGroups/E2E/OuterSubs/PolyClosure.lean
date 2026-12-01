import Mathlib
import GaloisGroups.E2E.Main.GroupOrder
import GaloisGroups.E2E.Interface.Computable

set_option linter.style.haveILetI false

/-!
# Polynomial closure and order tests for permutation groups

The model program of `Model.lean` needs three operations on a list of generators of a subgroup of
`Perm (Fin n)`:

* membership in the generated subgroup;
* the index (order modulo a subgroup) of an element over a subgroup;
* a polynomial-size list of candidate elements of the generated group.

This file provides them by the Schreier–Sims order computation of the public repository
(`GaloisGroups.E2E.Main.GroupOrder`):

* `memGenP gens x` is `decide (groupOrder n (x :: gens) = groupOrder n gens)`. The criterion
  `mem_genGroup_iff_groupOrder_cons` says that this equality holds exactly when
  `x ∈ Subgroup.closure {g | g ∈ gens}` (`memGenP_iff`); the `ψ`-lemmas of `FieldPart.lean`,
  `NormalForm.lean`, `ModelOK.lean` and `ModelSearch.lean` use this test.
* `modOrderP A0 z` is `groupOrder n (A0 ++ [z]) / groupOrder n A0`, the index of `⟨A0⟩` in
  `⟨A0, z⟩` (`modOrderP_eq_index`). When `⟨A0⟩` is normal in an ambient group `A` containing `z`
  (`hN` below), this index is the order of `z` modulo `⟨A0⟩`:
  `modOrderP_pow_mem` (`z ^ modOrderP A0 z ∈ ⟨A0⟩`), `pow_mem_genGroup_iff_dvd`
  (`z ^ j ∈ ⟨A0⟩ ↔ modOrderP A0 z ∣ j`) and `modOrderP_le_of_pow_mem` (minimality).
* `modelCandidates gA` lists the identity, the generators, their inverses and all products of two
  of these; its length is `4 * |gA| ^ 2 + 2 * |gA| + 1` (`length_modelCandidates`), hence
  polynomial in `n` when `|gA| ≤ n ^ 2` (`length_modelCandidates_le_of_length_le`).

## Cost

`groupOrderP` costs at most `K * (n + |gens| + 2) ^ K` primitive steps
(`cost_groupOrderP`, `GaloisGroups/E2E/Main/GroupOrder.lean:175`). Both `memGenP` and `modOrderP`
are defined from `groupOrder`, the result of the program `groupOrderP` (`run_groupOrderP_eq`); the
charged cost of the two runs they perform is bounded in `cost_two_groupOrderP`, `cost_memGenP` and
`cost_modOrderP`. Their local steps are the construction of `x :: gens` or `A0 ++ [z]` (at most
`|gens| + 1` list cells) and one comparison or division of natural numbers below `n!`, which is
polynomial in `n + |gens|`. No program in this file builds words of length up to `n!`, lists a
group or searches permutations.

## The order specification

`0 < modOrderP A0 z` holds for every `z` (`modOrderP_pos`); the meaningful dichotomy is
`modOrderP A0 z = 1 ↔ z ∈ ⟨A0⟩` (`modOrderP_eq_one_iff`), equivalently
`1 < modOrderP A0 z ↔ z ∉ ⟨A0⟩` (`one_lt_modOrderP_iff`). The power and divisibility statements
need the normality hypothesis `hN`: without it the index of `⟨A0⟩` in `⟨A0, z⟩` need not be the
order of `z` modulo `⟨A0⟩`. For the reflection `z = sr` of the dihedral group `D₁₀` and
`A₀ = ⟨s⟩`, the index is `5`, while `z ^ 2 = 1` and `z ^ 5 = z ∉ A₀`.
-/

namespace GaloisGroups.E2E.OuterSubs

open Equiv GaloisGroups.E2E

variable {n : ℕ}

/-! ### Membership by the order test -/

theorem genGroup_le_cons (gens : List (Perm (Fin n))) (x : Perm (Fin n)) :
    genGroup gens ≤ genGroup (x :: gens) :=
  genGroup_mono fun _ hg => List.mem_cons_of_mem x hg

theorem genGroup_cons_eq_of_mem {gens : List (Perm (Fin n))} {x : Perm (Fin n)}
    (hx : x ∈ genGroup gens) : genGroup (x :: gens) = genGroup gens := by
  refine le_antisymm ?_ (genGroup_le_cons gens x)
  rw [genGroup_le_iff]
  intro g hg
  rcases List.mem_cons.1 hg with rfl | hg
  · exact hx
  · exact mem_genGroup_of_mem hg

/-- **Membership criterion**: adjoining an element does not change the order of the generated
group iff the element already lies in it. -/
theorem mem_genGroup_iff_groupOrder_cons (gens : List (Perm (Fin n))) (x : Perm (Fin n)) :
    x ∈ genGroup gens ↔ groupOrder n (x :: gens) = groupOrder n gens := by
  constructor
  · intro hx
    rw [groupOrder_eq, groupOrder_eq, genGroup_cons_eq_of_mem hx]
  · intro h
    have hle := genGroup_le_cons gens x
    have hc : Nat.card (genGroup (x :: gens)) ≤ Nat.card (genGroup gens) := by
      rw [← groupOrder_eq, ← groupOrder_eq]
      exact le_of_eq h
    have heq : genGroup gens = genGroup (x :: gens) :=
      Subgroup.eq_of_le_of_card_ge hle hc
    have hx : x ∈ genGroup (x :: gens) := mem_genGroup_of_mem List.mem_cons_self
    rwa [← heq] at hx

/-- Membership in `⟨gens⟩` by the order test (`mem_genGroup_iff_groupOrder_cons`).

Uncharged local steps: the two orders computed by `groupOrderP` (`cost_two_groupOrderP`), the list
`x :: gens` and one comparison of natural numbers below `n!`. -/
def memGenP (gens : List (Perm (Fin n))) (x : Perm (Fin n)) : Bool :=
  decide (groupOrder n (x :: gens) = groupOrder n gens)

/-- `memGenP` is the subgroup test: membership in `⟨gens⟩` is the order test. -/
theorem memGenP_iff {gens : List (Perm (Fin n))} {x : Perm (Fin n)} :
    memGenP gens x = true ↔ x ∈ Subgroup.closure {g | g ∈ gens} := by
  rw [memGenP, decide_eq_true_eq, ← mem_genGroup_iff_groupOrder_cons]
  rfl

theorem memGenP_one (l : List (Perm (Fin n))) :
    memGenP l (1 : Perm (Fin n)) = true := by
  rw [memGenP_iff]
  exact Subgroup.one_mem _

theorem memGenP_of_mem {l : List (Perm (Fin n))} {x : Perm (Fin n)} (hx : x ∈ l) :
    memGenP l x = true := by
  rw [memGenP_iff]
  exact Subgroup.subset_closure hx

theorem memGenP_mul {l : List (Perm (Fin n))} {x y : Perm (Fin n)}
    (hx : memGenP l x = true) (hy : memGenP l y = true) : memGenP l (x * y) = true := by
  rw [memGenP_iff] at hx hy ⊢
  exact Subgroup.mul_mem _ hx hy

theorem memGenP_inv {l : List (Perm (Fin n))} {x : Perm (Fin n)}
    (hx : memGenP l x = true) : memGenP l x⁻¹ = true := by
  rw [memGenP_iff] at hx ⊢
  exact Subgroup.inv_mem _ hx

theorem memGenP_pow {l : List (Perm (Fin n))} {x : Perm (Fin n)}
    (hx : memGenP l x = true) (k : ℕ) : memGenP l (x ^ k) = true := by
  rw [memGenP_iff] at hx ⊢
  exact Subgroup.pow_mem _ hx k

/-- Monotonicity in the generating list. -/
theorem memGenP_of_le {l l' : List (Perm (Fin n))} {x : Perm (Fin n)}
    (h : ∀ y, y ∈ l → y ∈ l') (hx : memGenP l x = true) : memGenP l' x = true := by
  rw [memGenP_iff] at hx ⊢
  exact Subgroup.closure_mono (fun y hy => h y hy) hx

/-! ### The order of an element modulo a subgroup -/

/-- The order of `z` modulo the subgroup `⟨A0⟩`, as the index of `⟨A0⟩` in `⟨A0, z⟩`:
`groupOrder n (A0 ++ [z]) / groupOrder n A0` (`modOrderP_eq_index`).

Uncharged local steps: the two orders computed by `groupOrderP` (`cost_modOrderP`), the list
`A0 ++ [z]` and one division of natural numbers below `n!`. -/
def modOrderP (A0 : List (Perm (Fin n))) (z : Perm (Fin n)) : ℕ :=
  groupOrder n (A0 ++ [z]) / groupOrder n A0

/-- `⟨gens, z⟩` is generated by `⟨gens⟩` and the powers of `z`. -/
theorem genGroup_append_singleton (A0 : List (Perm (Fin n))) (z : Perm (Fin n)) :
    genGroup (A0 ++ [z]) = genGroup A0 ⊔ Subgroup.zpowers z := by
  rw [genGroup_append]
  congr 1
  show Subgroup.closure {g : Perm (Fin n) | g ∈ [z]} = Subgroup.zpowers z
  rw [Subgroup.zpowers_eq_closure]
  congr 1
  ext g
  simp

theorem genGroup_singleton_le_append (A0 : List (Perm (Fin n))) (z : Perm (Fin n)) :
    genGroup A0 ≤ genGroup (A0 ++ [z]) := by
  rw [genGroup_append]
  exact le_sup_left

theorem mem_genGroup_append_singleton (A0 : List (Perm (Fin n))) (z : Perm (Fin n)) :
    z ∈ genGroup (A0 ++ [z]) := by
  rw [genGroup_append_singleton]
  exact Subgroup.mem_sup_right (Subgroup.mem_zpowers z)

theorem genGroup_append_singleton_eq_of_mem {A0 : List (Perm (Fin n))} {z : Perm (Fin n)}
    (hz : z ∈ genGroup A0) : genGroup (A0 ++ [z]) = genGroup A0 := by
  rw [genGroup_append_singleton]
  exact sup_eq_left.2 (Subgroup.zpowers_le.2 hz)

theorem card_genGroup_pos (gens : List (Perm (Fin n))) : 0 < Nat.card (genGroup gens) := by
  have : Nonempty (genGroup gens) := ⟨⟨1, Subgroup.one_mem _⟩⟩
  exact Nat.card_pos

theorem groupOrder_pos (gens : List (Perm (Fin n))) : 0 < groupOrder n gens := by
  rw [groupOrder_eq]
  exact card_genGroup_pos gens

theorem card_mul_index_subgroupOf (A0 : List (Perm (Fin n))) (z : Perm (Fin n)) :
    Nat.card (genGroup A0) *
        ((genGroup A0).subgroupOf (genGroup (A0 ++ [z]))).index =
      Nat.card (genGroup (A0 ++ [z])) := by
  have h12 : genGroup A0 ≤ genGroup (A0 ++ [z]) := genGroup_singleton_le_append A0 z
  have h := Subgroup.card_mul_index (H := (genGroup A0).subgroupOf (genGroup (A0 ++ [z])))
  rwa [show Nat.card ((genGroup A0).subgroupOf (genGroup (A0 ++ [z]))) = Nat.card (genGroup A0)
    from Nat.card_congr (Subgroup.subgroupOfEquivOfLe h12).toEquiv] at h

/-- `modOrderP A0 z` is the index of `⟨A0⟩` in `⟨A0, z⟩`. -/
theorem modOrderP_eq_index (A0 : List (Perm (Fin n))) (z : Perm (Fin n)) :
    modOrderP A0 z
      = ((genGroup A0).subgroupOf (genGroup (A0 ++ [z]))).index := by
  rw [modOrderP, groupOrder_eq, groupOrder_eq, ← card_mul_index_subgroupOf,
    Nat.mul_div_right _ (card_genGroup_pos A0)]

/-- `modOrderP A0 z` is the relative index of `⟨A0⟩` in `⟨A0, z⟩`. -/
theorem modOrderP_eq_relIndex (A0 : List (Perm (Fin n))) (z : Perm (Fin n)) :
    modOrderP A0 z = (genGroup A0).relIndex (genGroup (A0 ++ [z])) :=
  modOrderP_eq_index A0 z

theorem modOrderP_pos (A0 : List (Perm (Fin n))) (z : Perm (Fin n)) :
    0 < modOrderP A0 z := by
  have h12 : genGroup A0 ≤ genGroup (A0 ++ [z]) := genGroup_singleton_le_append A0 z
  have hle : Nat.card (genGroup A0) ≤ Nat.card (genGroup (A0 ++ [z])) :=
    Subgroup.card_le_of_le h12
  rw [modOrderP, groupOrder_eq, groupOrder_eq]
  exact Nat.div_pos hle (card_genGroup_pos A0)

theorem modOrderP_eq_one_of_mem {A0 : List (Perm (Fin n))} {z : Perm (Fin n)}
    (hz : z ∈ genGroup A0) : modOrderP A0 z = 1 := by
  rw [modOrderP, groupOrder_eq, groupOrder_eq, genGroup_append_singleton_eq_of_mem hz,
    Nat.div_self (card_genGroup_pos A0)]

/-- The index exceeds `1` exactly outside the subgroup. -/
theorem one_lt_modOrderP_iff (A0 : List (Perm (Fin n))) (z : Perm (Fin n)) :
    1 < modOrderP A0 z ↔ z ∉ genGroup A0 := by
  have hzA2 : z ∈ genGroup (A0 ++ [z]) := mem_genGroup_append_singleton A0 z
  have hne : ((genGroup A0).subgroupOf (genGroup (A0 ++ [z]))) ≠ ⊤ ↔ z ∉ genGroup A0 := by
    rw [ne_eq, Subgroup.subgroupOf_eq_top]
    constructor
    · intro h hz
      exact h (le_of_eq (genGroup_append_singleton_eq_of_mem hz))
    · intro hz hle
      exact hz (hle hzA2)
  rw [modOrderP_eq_index]
  constructor
  · intro h hz
    have htop : ((genGroup A0).subgroupOf (genGroup (A0 ++ [z]))) = ⊤ := by
      by_contra hne'
      exact (hne.1 hne') hz
    rw [htop, Subgroup.index_top] at h
    omega
  · intro hz
    exact Subgroup.one_lt_index_of_ne_top (hne.2 hz)

/-- The index is `1` exactly for the elements of the subgroup. -/
theorem modOrderP_eq_one_iff (A0 : List (Perm (Fin n))) (z : Perm (Fin n)) :
    modOrderP A0 z = 1 ↔ z ∈ genGroup A0 := by
  constructor
  · intro h
    by_contra hz
    have hlt := (one_lt_modOrderP_iff A0 z).2 hz
    omega
  · exact modOrderP_eq_one_of_mem

/-! ### Order, powers and minimality under normality -/

/-- In a finite group `A2` with subgroup `A1`, if `A2` is generated by `A1` and an element `z` and
`A1` is normal in `A2`, then the class of `z` generates the quotient `A2 ⧸ A1`. -/
theorem zpowers_mk_quotient_eq_top {A1 A2 : Subgroup (Perm (Fin n))} {z : Perm (Fin n)}
    (h12 : A1 ≤ A2) (hz2 : z ∈ A2) (hN : (A1.subgroupOf A2).Normal)
    (hgen : A2 = A1 ⊔ Subgroup.zpowers z) :
    Subgroup.zpowers (QuotientGroup.mk' (A1.subgroupOf A2) (⟨z, hz2⟩ : A2)) = ⊤ := by
  haveI := hN
  have hLtop : (A1.subgroupOf A2) ⊔ Subgroup.zpowers (⟨z, hz2⟩ : A2) = ⊤ := by
    have hmap : Subgroup.map A2.subtype ((A1.subgroupOf A2) ⊔
        Subgroup.zpowers (⟨z, hz2⟩ : A2)) = A2 := by
      rw [Subgroup.map_sup, MonoidHom.map_zpowers, Subgroup.map_subgroupOf_eq_of_le h12]
      exact hgen.symm
    have htopmap : Subgroup.map A2.subtype (⊤ : Subgroup A2) = A2 := by
      rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
    have h1 : Subgroup.map A2.subtype ((A1.subgroupOf A2) ⊔
        Subgroup.zpowers (⟨z, hz2⟩ : A2)) = Subgroup.map A2.subtype (⊤ : Subgroup A2) := by
      rw [hmap, htopmap]
    have h2 := congrArg (fun M => M.comap A2.subtype) h1
    rwa [Subgroup.comap_map_eq_self_of_injective A2.subtype_injective,
      Subgroup.comap_map_eq_self_of_injective A2.subtype_injective] at h2
  have hmapbot : Subgroup.map (QuotientGroup.mk' (A1.subgroupOf A2)) (A1.subgroupOf A2) = ⊥ := by
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  have hmk : Subgroup.map (QuotientGroup.mk' (A1.subgroupOf A2))
      (Subgroup.zpowers (⟨z, hz2⟩ : A2)) = ⊤ := by
    have h1 : Subgroup.map (QuotientGroup.mk' (A1.subgroupOf A2))
        ((A1.subgroupOf A2) ⊔ Subgroup.zpowers (⟨z, hz2⟩ : A2)) = ⊤ := by
      rw [hLtop, Subgroup.map_top_of_surjective _
        (QuotientGroup.mk'_surjective (A1.subgroupOf A2))]
    rwa [Subgroup.map_sup, hmapbot, bot_sup_eq] at h1
  rw [← hmk, MonoidHom.map_zpowers]

/-- The index of `A1` in `A2 = ⟨A1, z⟩` is the order of the class of `z` in the quotient. -/
theorem orderOf_mk_quotient_eq_index {A1 A2 : Subgroup (Perm (Fin n))} {z : Perm (Fin n)}
    (h12 : A1 ≤ A2) (hz2 : z ∈ A2) (hN : (A1.subgroupOf A2).Normal)
    (hgen : A2 = A1 ⊔ Subgroup.zpowers z) :
    orderOf (QuotientGroup.mk' (A1.subgroupOf A2) (⟨z, hz2⟩ : A2)) =
      (A1.subgroupOf A2).index := by
  rw [orderOf_eq_card_of_zpowers_eq_top
      (zpowers_mk_quotient_eq_top h12 hz2 hN hgen), ← Subgroup.index_eq_card]

/-- The normality of `⟨A0⟩` in an ambient group `A` restricts to `⟨A0, z⟩`. -/
theorem normal_subgroupOf_append {A : Subgroup (Perm (Fin n))} {A0 : List (Perm (Fin n))}
    {z : Perm (Fin n)} (hA0 : genGroup A0 ≤ A) (hz : z ∈ A)
    (hN : ((genGroup A0).subgroupOf A).Normal) :
    ((genGroup A0).subgroupOf (genGroup (A0 ++ [z]))).Normal := by
  have h12 : genGroup A0 ≤ genGroup (A0 ++ [z]) := genGroup_singleton_le_append A0 z
  have h2A : genGroup (A0 ++ [z]) ≤ A := by
    rw [genGroup_append_singleton]
    exact sup_le hA0 (Subgroup.zpowers_le.2 hz)
  rw [Subgroup.normal_subgroupOf_iff_le_normalizer h12]
  exact h2A.trans ((Subgroup.normal_subgroupOf_iff_le_normalizer hA0).1 hN)

/-- **The power of `z` at the index lies in the subgroup**, when `⟨A0⟩` is normal in an ambient
group `A` containing `z`. -/
theorem modOrderP_pow_mem {A : Subgroup (Perm (Fin n))} {A0 : List (Perm (Fin n))}
    {z : Perm (Fin n)} (hA0 : genGroup A0 ≤ A) (hz : z ∈ A)
    (hN : ((genGroup A0).subgroupOf A).Normal) :
    z ^ modOrderP A0 z ∈ genGroup A0 := by
  have hN2 := normal_subgroupOf_append hA0 hz hN
  haveI := hN2
  have hz2 : z ∈ genGroup (A0 ++ [z]) := mem_genGroup_append_singleton A0 z
  have hpow := Subgroup.pow_index_mem ((genGroup A0).subgroupOf (genGroup (A0 ++ [z])))
    (⟨z, hz2⟩ : genGroup (A0 ++ [z]))
  rw [← modOrderP_eq_index] at hpow
  simpa [Subgroup.mem_subgroupOf] using hpow

/-- **Minimality**: under normality, a positive power of `z` lies in `⟨A0⟩` only at multiples of
`modOrderP A0 z`. -/
theorem modOrderP_dvd_of_pow_mem {A : Subgroup (Perm (Fin n))} {A0 : List (Perm (Fin n))}
    {z : Perm (Fin n)} (hA0 : genGroup A0 ≤ A) (hz : z ∈ A)
    (hN : ((genGroup A0).subgroupOf A).Normal) {j : ℕ}
    (hm : z ^ j ∈ genGroup A0) : modOrderP A0 z ∣ j := by
  have h12 : genGroup A0 ≤ genGroup (A0 ++ [z]) := genGroup_singleton_le_append A0 z
  have hN2 := normal_subgroupOf_append hA0 hz hN
  haveI := hN2
  have hz2 : z ∈ genGroup (A0 ++ [z]) := mem_genGroup_append_singleton A0 z
  have hgen : genGroup (A0 ++ [z]) = genGroup A0 ⊔ Subgroup.zpowers z :=
    genGroup_append_singleton A0 z
  have hqj : (QuotientGroup.mk' ((genGroup A0).subgroupOf (genGroup (A0 ++ [z])))
      (⟨z, hz2⟩ : genGroup (A0 ++ [z]))) ^ j = 1 := by
    have hgj : (⟨z, hz2⟩ : genGroup (A0 ++ [z])) ^ j =
        (⟨z ^ j, (genGroup (A0 ++ [z])).pow_mem hz2 j⟩ :
          genGroup (A0 ++ [z])) := Subtype.ext (by simp)
    rw [← map_pow, hgj, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      Subgroup.mem_subgroupOf]
    exact hm
  have hord : orderOf (QuotientGroup.mk' ((genGroup A0).subgroupOf (genGroup (A0 ++ [z])))
      (⟨z, hz2⟩ : genGroup (A0 ++ [z]))) =
      ((genGroup A0).subgroupOf (genGroup (A0 ++ [z]))).index :=
    orderOf_mk_quotient_eq_index h12 hz2 hN2 hgen
  have hdvd := orderOf_dvd_iff_pow_eq_one.2 hqj
  rwa [hord, ← modOrderP_eq_index] at hdvd

/-- **The powers of `z` in `⟨A0⟩` are exactly the multiples of `modOrderP A0 z`**, under
normality. -/
theorem pow_mem_genGroup_iff_dvd {A : Subgroup (Perm (Fin n))} {A0 : List (Perm (Fin n))}
    {z : Perm (Fin n)} (hA0 : genGroup A0 ≤ A) (hz : z ∈ A)
    (hN : ((genGroup A0).subgroupOf A).Normal) (j : ℕ) :
    z ^ j ∈ genGroup A0 ↔ modOrderP A0 z ∣ j := by
  constructor
  · exact modOrderP_dvd_of_pow_mem hA0 hz hN
  · rintro ⟨k, rfl⟩
    rw [pow_mul]
    exact (genGroup A0).pow_mem (modOrderP_pow_mem hA0 hz hN) k

/-- Minimality in the form used by the model search: no smaller positive exponent works. -/
theorem modOrderP_le_of_pow_mem {A : Subgroup (Perm (Fin n))} {A0 : List (Perm (Fin n))}
    {z : Perm (Fin n)} (hA0 : genGroup A0 ≤ A) (hz : z ∈ A)
    (hN : ((genGroup A0).subgroupOf A).Normal) {j : ℕ} (hj : 0 < j)
    (hm : z ^ j ∈ genGroup A0) : modOrderP A0 z ≤ j :=
  Nat.le_of_dvd hj (modOrderP_dvd_of_pow_mem hA0 hz hN hm)

/-- `memGenP` form of `pow_mem_genGroup_iff_dvd`, matching `pow_memGen_iff` of `FieldPart.lean`. -/
theorem pow_memGenP_iff_dvd {A : Subgroup (Perm (Fin n))} {A0 : List (Perm (Fin n))}
    {z : Perm (Fin n)} (hA0 : genGroup A0 ≤ A) (hz : z ∈ A)
    (hN : ((genGroup A0).subgroupOf A).Normal) (j : ℕ) :
    memGenP A0 (z ^ j) = true ↔ modOrderP A0 z ∣ j := by
  rw [memGenP_iff]
  change z ^ j ∈ genGroup A0 ↔ modOrderP A0 z ∣ j
  exact pow_mem_genGroup_iff_dvd hA0 hz hN j

/-- The `hpow` hypothesis of the `ψ`-lemmas: the index itself is a vanishing exponent. -/
theorem memGenP_pow_modOrderP {A : Subgroup (Perm (Fin n))} {A0 : List (Perm (Fin n))}
    {z : Perm (Fin n)} (hA0 : genGroup A0 ≤ A) (hz : z ∈ A)
    (hN : ((genGroup A0).subgroupOf A).Normal) :
    memGenP A0 (z ^ modOrderP A0 z) = true :=
  (pow_memGenP_iff_dvd hA0 hz hN _).2 dvd_rfl

/-- The `hlt` hypothesis of the `ψ`-lemmas: no smaller positive exponent vanishes. -/
theorem memGenP_pow_eq_false {A : Subgroup (Perm (Fin n))} {A0 : List (Perm (Fin n))}
    {z : Perm (Fin n)} (hA0 : genGroup A0 ≤ A) (hz : z ∈ A)
    (hN : ((genGroup A0).subgroupOf A).Normal) {j : ℕ} (hj : 0 < j)
    (hje : j < modOrderP A0 z) : memGenP A0 (z ^ j) = false := by
  cases hb : memGenP A0 (z ^ j) with
  | false => rfl
  | true =>
    exfalso
    have hdvd := (pow_memGenP_iff_dvd hA0 hz hN j).1 hb
    have hle := Nat.le_of_dvd hj hdvd
    omega

/-! ### Cost: two runs of `groupOrderP` -/

/-- The `cost_groupOrderP` bound with the polynomial displayed. -/
theorem cost_groupOrderP_le_poly {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) (gens : List (Perm (Fin n))),
      (groupOrderP n gens).cost O ≤ K * (n + gens.length + 2) ^ K :=
  cost_groupOrderP hO

/-- **Two runs of `groupOrderP`**: this is the charged part of `memGenP` and of `modOrderP`. The
second list has at most one generator more than the first. -/
theorem cost_two_groupOrderP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) (gens gens' : List (Perm (Fin n))),
      gens'.length ≤ gens.length + 1 →
      (groupOrderP n gens).cost O + (groupOrderP n gens').cost O ≤
        K * (n + gens.length + 3) ^ K := by
  obtain ⟨K, hK⟩ := cost_groupOrderP_le_poly hO
  refine ⟨2 * K, fun n gens gens' hlen => ?_⟩
  set N := n + gens.length + 2 with hN
  have h1 : (groupOrderP n gens).cost O ≤ K * (N + 1) ^ K := by
    refine (hK n gens).trans ?_
    rw [hN]
    exact Nat.mul_le_mul_left K (Nat.pow_le_pow_left (by omega) K)
  have h2 : (groupOrderP n gens').cost O ≤ K * (N + 1) ^ K := by
    refine (hK n gens').trans ?_
    exact Nat.mul_le_mul_left K (Nat.pow_le_pow_left (by omega) K)
  calc (groupOrderP n gens).cost O + (groupOrderP n gens').cost O
      ≤ K * (N + 1) ^ K + K * (N + 1) ^ K := Nat.add_le_add h1 h2
    _ = 2 * K * (N + 1) ^ K := by ring
    _ ≤ 2 * K * (n + gens.length + 3) ^ (2 * K) := by
        rw [hN]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

/-- The charged part of `memGenP`: the two orders of `gens` and `x :: gens`. -/
theorem cost_memGenP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) (gens : List (Perm (Fin n))) (x : Perm (Fin n)),
      (groupOrderP n (x :: gens)).cost O + (groupOrderP n gens).cost O ≤
        K * (n + gens.length + 3) ^ K := by
  obtain ⟨K, hK⟩ := cost_two_groupOrderP hO
  refine ⟨K, fun n gens x => ?_⟩
  rw [Nat.add_comm]
  exact hK n gens (x :: gens) (by simp)

/-- The charged part of `modOrderP`: the two orders of `A0` and `A0 ++ [z]`. -/
theorem cost_modOrderP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) (A0 : List (Perm (Fin n))) (z : Perm (Fin n)),
      (groupOrderP n (A0 ++ [z])).cost O + (groupOrderP n A0).cost O ≤
        K * (n + A0.length + 3) ^ K := by
  obtain ⟨K, hK⟩ := cost_two_groupOrderP hO
  refine ⟨K, fun n A0 z => ?_⟩
  rw [Nat.add_comm]
  exact hK n A0 (A0 ++ [z]) (by simp)

/-! ### A polynomial-size candidate set for the model search

`modelCandidates gA` lists the identity, the generators of `A = ⟨gA⟩`, their inverses and all
products of two of these: the words of length at most two in `gA` and its inverses. Its size is
quadratic in `|gA|`, hence polynomial in `n` when the recognition returns at most `n ^ 2`
generators (`length_modelCandidates_le_of_length_le`).
-/

theorem length_flatMap_mul {α β : Type*} (l₁ l₂ : List α) (f : α → α → β) :
    (l₁.flatMap fun a => l₂.map fun b => f a b).length = l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
      Nat.succ_mul]
    ring

/-- `l` together with the inverses of its elements. -/
def symmP (l : List (Perm (Fin n))) : List (Perm (Fin n)) :=
  l ++ l.map Inv.inv

theorem mem_symmP {l : List (Perm (Fin n))} {x : Perm (Fin n)} :
    x ∈ symmP l ↔ x ∈ l ∨ x⁻¹ ∈ l := by
  rw [symmP, List.mem_append, List.mem_map]
  constructor
  · rintro (h | ⟨y, hy, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (by simpa using hy)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨x⁻¹, h, by simp⟩

theorem inv_mem_symmP {l : List (Perm (Fin n))} {x : Perm (Fin n)} (hx : x ∈ symmP l) :
    x⁻¹ ∈ symmP l := by
  rw [mem_symmP] at hx ⊢
  rcases hx with h | h
  · exact Or.inr (by simpa using h)
  · exact Or.inl (by simpa using h)

theorem length_symmP (l : List (Perm (Fin n))) : (symmP l).length = 2 * l.length := by
  simp [symmP, Nat.two_mul]

/-- All products `a * b` with `a`, `b` in `l`. -/
def pairProducts (l : List (Perm (Fin n))) : List (Perm (Fin n)) :=
  l.flatMap fun a => l.map fun b => a * b

theorem length_pairProducts (l : List (Perm (Fin n))) :
    (pairProducts l).length = l.length * l.length :=
  length_flatMap_mul l l (fun a b => a * b)

theorem mem_pairProducts {l : List (Perm (Fin n))} {a b : Perm (Fin n)}
    (ha : a ∈ l) (hb : b ∈ l) : a * b ∈ pairProducts l :=
  List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨b, hb, rfl⟩⟩

/-- **The candidate set of the model search**: identity, generators, inverses and products of two
elements of `symmP gA`. The words of length at most two in `gA` and its inverses. -/
def modelCandidates (gA : List (Perm (Fin n))) : List (Perm (Fin n)) :=
  (1 : Perm (Fin n)) :: (symmP gA ++ pairProducts (symmP gA))

theorem one_mem_modelCandidates (gA : List (Perm (Fin n))) :
    (1 : Perm (Fin n)) ∈ modelCandidates gA :=
  List.mem_cons_self

theorem mem_modelCandidates_of_mem {gA : List (Perm (Fin n))} {g : Perm (Fin n)}
    (hg : g ∈ gA) : g ∈ modelCandidates gA := by
  refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
  exact List.mem_append_left _ hg

theorem inv_mem_modelCandidates {gA : List (Perm (Fin n))} {g : Perm (Fin n)}
    (hg : g ∈ gA) : g⁻¹ ∈ modelCandidates gA := by
  refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
  exact List.mem_append_right _ (List.mem_map.2 ⟨g, hg, rfl⟩)

theorem mul_mem_modelCandidates {gA : List (Perm (Fin n))} {a b : Perm (Fin n)}
    (ha : a ∈ gA) (hb : b ∈ gA) : a * b ∈ modelCandidates gA := by
  refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
  exact mem_pairProducts (List.mem_append_left _ ha) (List.mem_append_left _ hb)

theorem mem_modelCandidates_symm {gA : List (Perm (Fin n))} {g : Perm (Fin n)}
    (hg : g ∈ symmP gA) : g ∈ modelCandidates gA :=
  List.mem_cons_of_mem _ (List.mem_append_left _ hg)

theorem mul_mem_modelCandidates_symm {gA : List (Perm (Fin n))} {a b : Perm (Fin n)}
    (ha : a ∈ symmP gA) (hb : b ∈ symmP gA) : a * b ∈ modelCandidates gA :=
  List.mem_cons_of_mem _ (List.mem_append_right _ (mem_pairProducts ha hb))

theorem length_modelCandidates (gA : List (Perm (Fin n))) :
    (modelCandidates gA).length = 4 * gA.length ^ 2 + 2 * gA.length + 1 := by
  simp only [modelCandidates, List.length_cons, List.length_append, length_symmP,
    length_pairProducts, pow_two]
  ring

/-- The size of the candidate set is quadratic in the number of generators. -/
theorem length_modelCandidates_le (gA : List (Perm (Fin n))) :
    (modelCandidates gA).length ≤ 5 * (gA.length + 1) ^ 2 := by
  rw [length_modelCandidates]
  nlinarith [Nat.zero_le gA.length]

/-- The size of the candidate set in terms of `n`, when `gA.length ≤ n ^ 2` (the size of a Sims
generating set, `length_le_of_tInv` in `Main/GroupOrderSift.lean`). -/
theorem length_modelCandidates_le_of_length_le {gA : List (Perm (Fin n))}
    (h : gA.length ≤ n * n) :
    (modelCandidates gA).length ≤ 5 * (n * n + 1) ^ 2 :=
  (length_modelCandidates_le gA).trans
    (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (by omega) 2))

/-- Pairs of candidates: the search space of `(z₁, z₀)`. -/
def modelCandidatePairs (gA : List (Perm (Fin n))) :
    List (Perm (Fin n) × Perm (Fin n)) :=
  (modelCandidates gA).flatMap fun a => (modelCandidates gA).map fun b => (a, b)

theorem length_modelCandidatePairs (gA : List (Perm (Fin n))) :
    (modelCandidatePairs gA).length = (modelCandidates gA).length ^ 2 := by
  rw [modelCandidatePairs, length_flatMap_mul, pow_two]

/-- The pair search space has polynomial size. -/
theorem length_modelCandidatePairs_le (gA : List (Perm (Fin n))) :
    (modelCandidatePairs gA).length ≤ 25 * (gA.length + 1) ^ 4 := by
  rw [length_modelCandidatePairs]
  calc (modelCandidates gA).length ^ 2 ≤ (5 * (gA.length + 1) ^ 2) ^ 2 :=
        Nat.pow_le_pow_left (length_modelCandidates_le gA) 2
    _ = 25 * (gA.length + 1) ^ 4 := by ring

/-! ### Computability audit -/

#assert_computable GaloisGroups.E2E.OuterSubs.memGenP
#assert_computable GaloisGroups.E2E.OuterSubs.modOrderP
#assert_computable GaloisGroups.E2E.OuterSubs.symmP
#assert_computable GaloisGroups.E2E.OuterSubs.pairProducts
#assert_computable GaloisGroups.E2E.OuterSubs.modelCandidates
#assert_computable GaloisGroups.E2E.OuterSubs.modelCandidatePairs

end GaloisGroups.E2E.OuterSubs
