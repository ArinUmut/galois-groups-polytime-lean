import Mathlib

/-!
# Cycle type and minimal periods

For a permutation `π` of a finite set, the part `k` of the cycle type (fixed points counted as
`1`-cycles, Mathlib's `Equiv.Perm.partition`) occurs exactly `#{x | minimalPeriod π x = k} / k`
times. This is the combinatorial half of the partition form of Dedekind's theorem
(`FrobCycleType`, E.5, G.29): it reduces the cycle type of a Frobenius element to the orbit sizes
of the roots.
-/

open Equiv Finset

namespace GaloisGroups.E2E.NumberTheory

section PermPeriod

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The minimal period of a moved point is the length of its cycle. -/
theorem minimalPeriod_eq_card_support_cycleOf (π : Perm X) {x : X} (hx : π x ≠ x) :
    Function.minimalPeriod π x = (π.cycleOf x).support.card := by
  have hc := π.isCycle_cycleOf hx
  have hcx : π.cycleOf x x ≠ x := by rwa [Perm.cycleOf_apply_self]
  have key : ∀ n, Function.IsPeriodicPt π n x ↔ (π.cycleOf x).support.card ∣ n := by
    intro n
    change (⇑π)^[n] x = x ↔ _
    rw [Perm.iterate_eq_pow, ← Perm.cycleOf_pow_apply_self, ← hc.pow_eq_one_iff' hcx,
      ← orderOf_dvd_iff_pow_eq_one, hc.orderOf]
  apply Nat.dvd_antisymm
  · rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, key]
  · rw [← key]; exact Function.isPeriodicPt_minimalPeriod π x

/-- Fixed points are the points of period `1`. -/
theorem card_minimalPeriod_eq_one (π : Perm X) :
    (univ.filter fun x => Function.minimalPeriod π x = 1).card =
      Fintype.card X - π.support.card := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset X)) (fun x => π x = x)
  have hs : π.support = univ.filter fun x => ¬ π x = x := by
    ext x; simp [Perm.mem_support]
  have h1 : (univ.filter fun x => Function.minimalPeriod π x = 1) = univ.filter fun x => π x = x := by
    ext x; simp only [mem_filter, mem_univ, true_and]
    exact Function.minimalPeriod_eq_one_iff_isFixedPt
  rw [h1, hs, card_univ] at *
  omega

/-- For `k ≥ 2`, the number of `k`-cycles times `k` is the number of points of period `k`. -/
theorem count_cycleType_mul (π : Perm X) {k : ℕ} (hk : 2 ≤ k) :
    π.cycleType.count k * k = (univ.filter fun x => Function.minimalPeriod π x = k).card := by
  set T := π.cycleFactorsFinset.filter fun c => c.support.card = k
  have hcount : π.cycleType.count k = T.card := by
    rw [Perm.cycleType_def, Multiset.count_map]
    simp only [Function.comp_apply, T, Finset.card_def]
    congr 1
    apply Multiset.filter_congr
    intro c _
    exact eq_comm
  have hsum : T.card * k = (T.biUnion Perm.support).card := by
    rw [card_biUnion]
    · rw [Finset.sum_congr rfl (fun c hc => (mem_filter.1 hc).2), sum_const, smul_eq_mul]
    · intro c hc d hd hcd
      exact (Perm.cycleFactorsFinset_pairwise_disjoint π (mem_filter.1 hc).1
        (mem_filter.1 hd).1 hcd).disjoint_support
  have hset : T.biUnion Perm.support = univ.filter fun x => Function.minimalPeriod π x = k := by
    ext x
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, T]
    constructor
    · rintro ⟨c, ⟨hc, hck⟩, hx⟩
      have hcx := Perm.cycle_is_cycleOf hx hc
      have hxs : π x ≠ x := Perm.mem_support.1 (Perm.mem_cycleFactorsFinset_support_le hc hx)
      rw [minimalPeriod_eq_card_support_cycleOf π hxs, ← hcx, hck]
    · intro hx
      have hxs : π x ≠ x := by
        intro h
        have : Function.minimalPeriod π x = 1 := Function.minimalPeriod_eq_one_iff_isFixedPt.2 h
        omega
      refine ⟨π.cycleOf x, ⟨Perm.cycleOf_mem_cycleFactorsFinset_iff.2 (Perm.mem_support.2 hxs), ?_⟩,
        Perm.mem_support_cycleOf_iff.2 ⟨Perm.SameCycle.refl _ _, Perm.mem_support.2 hxs⟩⟩
      rw [← minimalPeriod_eq_card_support_cycleOf π hxs, hx]
  rw [hcount, hsum, hset]

/-- The part `k > 0` occurs in the cycle type (with fixed points) `#{x | period k} / k` times. -/
theorem count_partition_mul (π : Perm X) {k : ℕ} (hk : 0 < k) :
    π.partition.parts.count k * k = (univ.filter fun x => Function.minimalPeriod π x = k).card := by
  simp only [Perm.partition, Multiset.count_add, Multiset.count_replicate]
  rcases Nat.lt_or_ge k 2 with h1 | h2
  · obtain rfl : k = 1 := by omega
    have h0 : π.cycleType.count 1 = 0 :=
      Multiset.count_eq_zero.2 fun h => by have := Perm.two_le_of_mem_cycleType h; omega
    rw [h0, card_minimalPeriod_eq_one]
    simp
  · split_ifs with hh
    · omega
    · rw [add_zero]
      exact count_cycleType_mul π h2

/-- **Cycle type from periods.** If a multiset `m` of positive integers has, for every `k > 0`,
`count k m · k = #{x | minimalPeriod π x = k}`, then `m` is the cycle type of `π` with fixed points
counted as `1`-cycles. -/
theorem partition_parts_eq_of_count (π : Perm X) (m : Multiset ℕ) (hpos : ∀ k ∈ m, 0 < k)
    (h : ∀ k, 0 < k → m.count k * k = (univ.filter fun x => Function.minimalPeriod π x = k).card) :
    π.partition.parts = m := by
  ext k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Multiset.count_eq_zero.2 (fun h0 => (Nat.lt_irrefl 0 (π.partition.parts_pos h0))),
      Multiset.count_eq_zero.2 (fun h0 => Nat.lt_irrefl 0 (hpos 0 h0))]
  · have := (count_partition_mul π hk).trans (h k hk).symm
    exact Nat.eq_of_mul_eq_mul_right hk this

end PermPeriod

end GaloisGroups.E2E.NumberTheory
