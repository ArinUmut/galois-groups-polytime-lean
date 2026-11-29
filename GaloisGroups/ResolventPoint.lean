import Mathlib

/-!
# Choosing the integer `c` in the resolvent construction (Lemma 2.5)

Let `R` be an integral domain of characteristic zero and `S` a finite set of nonzero polynomials
over `R` of degree at most `d`. Then some integer `1 ≤ c ≤ d |S| + 1` is a root of none of them
(`exists_nat_not_root`).

In Lemma 2.5 the polynomials are `φ_c(T) - φ_c(T')` for pairs `T ≠ T'` of `t`-sets, viewed as
polynomials in `c` of degree at most `2t`. They are nonzero because two distinct `t`-sets differ
in some power sum `p_j`, `j ≤ 2t`. So some `c ≤ 2t (|Ω_t| choose 2) + 1` makes `φ_c` injective.
`exists_injective_eval` states this in the form used there.
-/

namespace GaloisGroups

open Polynomial

/-- **A common non-root among the first `d |S| + 1` positive integers.** -/
theorem exists_nat_not_root {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (S : Finset R[X]) (d : ℕ) (hS : ∀ P ∈ S, P ≠ 0 ∧ P.natDegree ≤ d) :
    ∃ c ∈ Finset.Icc 1 (d * S.card + 1), ∀ P ∈ S, P.eval (c : R) ≠ 0 := by
  classical
  let Z : Finset R := S.biUnion fun P => P.roots.toFinset
  have hZ : Z.card ≤ d * S.card := by
    calc Z.card ≤ ∑ P ∈ S, P.roots.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _P ∈ S, d := Finset.sum_le_sum fun P hP =>
          (Multiset.toFinset_card_le _).trans ((card_roots' P).trans (hS P hP).2)
      _ = d * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  let T : Finset R := (Finset.Icc 1 (d * S.card + 1)).image (fun c : ℕ => (c : R))
  have hT : T.card = d * S.card + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
    omega
  obtain ⟨x, hxT, hxZ⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : Z.card < T.card)
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hxT
  refine ⟨c, hc, fun P hP hroot => hxZ ?_⟩
  exact Finset.mem_biUnion.2 ⟨P, hP, Multiset.mem_toFinset.2 ((mem_roots (hS P hP).1).2 hroot)⟩

/-- **Lemma 2.5, choice of `c`.** Let `φ : X → R[X]` assign to each element of a finite set `X` a
polynomial in `c`, such that `φ x - φ y` is nonzero of degree at most `d` whenever `x ≠ y`. Then for
some integer `1 ≤ c ≤ d |X|² + 1` the values `φ x (c)` are pairwise distinct. -/
theorem exists_injective_eval {R X : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [Fintype X] [DecidableEq X] (φ : X → R[X]) (d : ℕ)
    (hφ : ∀ x y, x ≠ y → φ x - φ y ≠ 0 ∧ (φ x - φ y).natDegree ≤ d) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ d * Fintype.card X ^ 2 + 1 ∧
      Function.Injective fun x => (φ x).eval (c : R) := by
  classical
  let S : Finset R[X] :=
    ((Finset.univ : Finset (X × X)).filter fun p => p.1 ≠ p.2).image fun p => φ p.1 - φ p.2
  have hS : ∀ P ∈ S, P ≠ 0 ∧ P.natDegree ≤ d := by
    intro P hP
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hP
    exact hφ p.1 p.2 (Finset.mem_filter.1 hp).2
  have hcard : S.card ≤ Fintype.card X ^ 2 := by
    calc S.card ≤ ((Finset.univ : Finset (X × X)).filter fun p => p.1 ≠ p.2).card :=
          Finset.card_image_le
      _ ≤ (Finset.univ : Finset (X × X)).card := Finset.card_filter_le _ _
      _ = Fintype.card X ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, sq]
  obtain ⟨c, hc, hroot⟩ := exists_nat_not_root S d hS
  rw [Finset.mem_Icc] at hc
  refine ⟨c, hc.1, hc.2.trans (by have := Nat.mul_le_mul_left d hcard; omega), ?_⟩
  intro x y hxy
  by_contra hne
  apply hroot (φ x - φ y)
    (Finset.mem_image.2 ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩, rfl⟩)
  rw [eval_sub]
  exact sub_eq_zero.2 hxy

end GaloisGroups
