import Mathlib
import GaloisGroups.E2E.Cameron.Branch

/-!
# Maróti's theorem and the opening claim of §3

* `MarotiTheorem` [Mar02, Thm 1.1], as a hypothesis. The Mathieu case enters only through its degree.
* `card_wr`: `|S_m ≀ S_r| = (m!)^r r!`; `card_le_of_isCameron`: a Cameron group has order at most
  `(m!)^r r!`.
* `large_order_giant_or_cameron` (opening of §3, step 6 of the algorithm of Theorem A): a primitive group
  of degree `n > 24` and order at least `n^{1+⌊log₂ n⌋}` is a giant or a Cameron group with `m ≥ 5`.
-/

namespace GaloisGroups

open Equiv Finset

/-- **Maróti's theorem** [Mar02, Thm 1.1] (A. Maróti, *On the orders of primitive groups*, J. Algebra 258
(2002), 631–640), as stated in Theorem 2.7: a primitive group `G` of degree `n` is a giant, a Cameron
group, one of `M₁₁, M₁₂, M₂₃, M₂₄` in a 4-transitive action, or satisfies
`|G| ≤ n ∏_{i=0}^{⌊log₂ n⌋-1} (n - 2^i)`. Used form: the Mathieu case is recorded by its degree
`n ∈ {11, 12, 23, 24}`. -/
def MarotiTheorem : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (G : Subgroup (Perm Ω)), MulAction.IsPreprimitive G Ω →
    alternatingGroup Ω ≤ G ∨ (∃ m k r, IsCameron G m k r) ∨
      Fintype.card Ω ∈ ({11, 12, 23, 24} : Finset ℕ) ∨
      Nat.card G ≤ Fintype.card Ω * ∏ i ∈ range (Nat.log 2 (Fintype.card Ω)), (Fintype.card Ω - 2 ^ i)

theorem card_wr (m r : ℕ) : Nat.card (Wr m r) = m.factorial ^ r * r.factorial := by
  rw [SemidirectProduct.card, Nat.card_fun, Nat.card_perm, Nat.card_perm, Nat.card_eq_fintype_card,
    Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem card_le_of_isCameron {Ω : Type} {G : Subgroup (Perm Ω)} {m k r : ℕ}
    (h : IsCameron G m k r) : Nat.card G ≤ m.factorial ^ r * r.factorial := by
  obtain ⟨-, -, -, ι, -, hle⟩ := h
  have : Finite (Wr m r) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have : Finite (actVia ι).range := Finite.of_surjective _ (actVia ι).rangeRestrict_surjective
  rw [← card_wr]
  exact (Subgroup.card_le_of_le hle).trans
    (Nat.card_le_card_of_surjective _ (actVia ι).rangeRestrict_surjective)

theorem card_of_isCameron {Ω : Type} [Fintype Ω] {G : Subgroup (Perm Ω)} {m k r : ℕ}
    (h : IsCameron G m k r) : Fintype.card Ω = (m.choose k) ^ r := by
  obtain ⟨-, -, -, ι, -, -⟩ := h
  rw [Fintype.card_congr ι, Fintype.card_fun, Fintype.card_finset_len, Fintype.card_fin,
    Fintype.card_fin]

/-- `∏_{i<L} (n - 2^i) < n^L` for `n ≥ 1`, `L ≥ 1`. -/
theorem prod_sub_pow_lt {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L) :
    ∏ i ∈ range L, (n - 2 ^ i) < n ^ L := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  rw [prod_range_succ', pow_succ]
  have h1 : ∏ i ∈ range L', (n - 2 ^ (i + 1)) ≤ n ^ L' := by
    have := prod_le_pow_card (range L') (fun i => n - 2 ^ (i + 1)) n (fun i _ => Nat.sub_le _ _)
    rwa [card_range] at this
  have hpos : 0 < n ^ L' := Nat.pow_pos (by omega)
  calc (∏ i ∈ range L', (n - 2 ^ (i + 1))) * (n - 2 ^ 0) ≤ n ^ L' * (n - 1) := by
        rw [pow_zero]
        exact Nat.mul_le_mul_right _ h1
    _ < n ^ L' * n := Nat.mul_lt_mul_of_pos_left (by omega) hpos

/-- **Opening claim of §3; step 6 of the algorithm of Theorem A** (under Maróti's theorem). A primitive
group of degree `n > 24` with `|G| ≥ n^{1+⌊log₂ n⌋}` is a giant or a Cameron group with `m ≥ 5`. -/
theorem large_order_giant_or_cameron (hMar : MarotiTheorem) {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (G : Subgroup (Perm Ω)) (hprim : MulAction.IsPreprimitive G Ω) (hn : 24 < Fintype.card Ω)
    (hord : Fintype.card Ω ^ (1 + Nat.log 2 (Fintype.card Ω)) ≤ Nat.card G) :
    alternatingGroup Ω ≤ G ∨ ∃ m k r, 5 ≤ m ∧ IsCameron G m k r := by
  set n := Fintype.card Ω with hn_def
  rcases hMar Ω G hprim with h | ⟨m, k, r, hC⟩ | hM | hsmall
  · exact Or.inl h
  · by_cases h5 : 5 ≤ m
    · exact Or.inr ⟨m, k, r, h5, hC⟩
    · exfalso
      have hk := hC.1
      have hkm := hC.2.1
      have hk1 : k = 1 := by omega
      subst hk1
      have hnm : n = m ^ r := by rw [hn_def, card_of_isCameron hC, Nat.choose_one_right]
      have hbound := cameron_small_m_bound (m := m) (r := r) (by omega) (by omega) (by omega)
      have := card_le_of_isCameron hC
      rw [← hnm] at hbound
      omega
  · simp only [mem_insert, mem_singleton] at hM
    omega
  · exfalso
    rw [← hn_def] at hsmall
    have hL : 1 ≤ Nat.log 2 n := Nat.log_pos (by norm_num) (by omega)
    have hlt := prod_sub_pow_lt (n := n) (by omega) hL
    have : n * ∏ i ∈ range (Nat.log 2 n), (n - 2 ^ i) < n ^ (1 + Nat.log 2 n) := by
      rw [pow_add, pow_one]
      exact Nat.mul_lt_mul_of_pos_left hlt (by omega)
    omega

end GaloisGroups
