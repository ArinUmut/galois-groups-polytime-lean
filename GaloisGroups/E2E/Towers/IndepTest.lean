import GaloisGroups.E2E.Towers.Stoll

/-!
# The independence test of Corollary 6.1

The proof of Corollary 6.1 decides whether `D_1, …, D_r ∈ ℚˣ` are independent modulo squares
without factoring integers: factor refinement [BDS93] gives a coprime base of `|D_1|, …, |D_r|`;
base elements that are perfect squares are replaced by their square roots until none is a square;
then independence is linear algebra over `𝔽₂` on the exponent vectors and the signs. This file
proves the correctness of the last two steps.

* `isSquare_prod_pow_iff`: for pairwise coprime non-squares `b_k`, `∏ b_k ^ e_k` is a square iff
  every `e_k` is even.
* `exists_nonsquare_base`: the square-root replacement terminates in a pairwise coprime base of
  non-squares `> 1`, with exponents multiplied accordingly.
* `isSquare_prod_D_iff`, `cor61_test`: if `D_i = (-1)^{s_i} ∏_k b_k^{E_{ik}}` over such a base,
  then `∏_i D_i^{v_i}` is a square iff `∑_i v_i row_i = 0`, where `row_i = (s_i, E_{i·} mod 2)`;
  hence `D_1, …, D_r` are independent modulo `ℚ^{×2}` iff the rows are linearly independent over
  `𝔽₂`.

The running time of factor refinement is the result of [BDS93] (E. Bach, J. Driscoll and
J. Shallit, *Factor refinement*, J. Algorithms 15 (1993), 199–222); it concerns the cost of the
algorithm and does not enter the correctness statements here.
-/

namespace GaloisGroups

open Finset

/-- **Square test over a coprime base.** If the `b k` are pairwise coprime and none is a square,
then `∏ k, b k ^ e k` is a square iff every `e k` is even. -/
theorem isSquare_prod_pow_iff {m : ℕ} (b : Fin m → ℕ) (hcop : Pairwise (Function.onFun Nat.Coprime b))
    (hns : ∀ k, ¬ IsSquare (b k)) (e : Fin m → ℕ) :
    IsSquare (∏ k, b k ^ e k) ↔ ∀ k, Even (e k) := by
  have hb0 : ∀ k, b k ≠ 0 := fun k h => hns k (h ▸ ⟨0, rfl⟩)
  constructor
  · intro hsq k
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    obtain ⟨p, hp, hpodd'⟩ : ∃ p, p.Prime ∧ Odd ((b k).factorization p) := by
      have := hns k
      rw [Nat.isSquare_iff_even_factorization] at this
      push Not at this
      exact this
    have hpodd : ¬ Even ((b k).factorization p) := Nat.not_even_iff_odd.mpr hpodd'
    rw [Nat.isSquare_iff_even_factorization] at hsq
    have hfac := hsq p hp
    rw [Nat.factorization_prod fun l _ => pow_ne_zero _ (hb0 l), Finsupp.finsetSum_apply,
      Finset.sum_eq_single k] at hfac
    · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.even_mul] at hfac
      rcases hfac with h | h
      · exact (Nat.not_even_iff_odd.mpr hodd) h
      · exact hpodd h
    · intro l _ hlk
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have hpk : p ∣ b k := by
        by_contra hnd
        exact hpodd (by rw [Nat.factorization_eq_zero_of_not_dvd hnd]; exact Even.zero)
      have hnot : ¬ p ∣ b l := by
        intro hpl
        have h1 : p ∣ Nat.gcd (b k) (b l) := Nat.dvd_gcd hpk hpl
        rw [hcop (Ne.symm hlk)] at h1
        exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
      rw [Nat.factorization_eq_zero_of_not_dvd hnot, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ k) h
  · intro h
    choose t ht using h
    refine ⟨∏ k, b k ^ t k, ?_⟩
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [ht k, pow_add]

/-! ### Square-root replacement -/

/-- A representation of `n` integers over a base: `|a i| = ∏ k, b k ^ E i k`. -/
def BaseRep {r m : ℕ} (a : Fin r → ℕ) (b : Fin m → ℕ) (E : Fin r → Fin m → ℕ) : Prop :=
  ∀ i, a i = ∏ k, b k ^ E i k

/-- **Square-root replacement terminates.** From a pairwise coprime base of integers `> 1`
representing `a`, replacing perfect squares by their square roots gives a pairwise coprime base of
non-squares `> 1` representing `a`. The measure `∑ k, b k` decreases at each replacement. -/
theorem exists_nonsquare_base {r : ℕ} (a : Fin r → ℕ) :
    ∀ (N m : ℕ) (b : Fin m → ℕ) (E : Fin r → Fin m → ℕ), ∑ k, b k ≤ N →
      Pairwise (Function.onFun Nat.Coprime b) → (∀ k, 1 < b k) → BaseRep a b E →
      ∃ (b' : Fin m → ℕ) (E' : Fin r → Fin m → ℕ), Pairwise (Function.onFun Nat.Coprime b') ∧
        (∀ k, 1 < b' k) ∧ (∀ k, ¬ IsSquare (b' k)) ∧ BaseRep a b' E' := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro m b E hN hcop hgt hrep
    by_cases hsq : ∃ k, IsSquare (b k)
    · obtain ⟨k, c, hc⟩ := hsq
      -- replace `b k = c * c` by `c` and double the exponents of `b k`
      have hc1 : 1 < c := by
        by_contra h
        push Not at h
        have := hgt k
        interval_cases c <;> simp_all
      let b₁ : Fin m → ℕ := Function.update b k c
      let E₁ : Fin r → Fin m → ℕ := fun i l => if l = k then 2 * E i l else E i l
      have hlt : ∑ l, b₁ l < ∑ l, b l := by
        apply Finset.sum_lt_sum
        · intro l _
          by_cases hl : l = k
          · subst hl
            simp only [b₁, Function.update_self, hc]
            nlinarith
          · simp [b₁, Function.update_of_ne hl]
        · refine ⟨k, Finset.mem_univ k, ?_⟩
          simp only [b₁, Function.update_self, hc]
          nlinarith
      refine ih (∑ l, b₁ l) (by omega) m b₁ E₁ le_rfl ?_ ?_ ?_
      · intro l l' hll'
        simp only [Function.onFun, b₁]
        by_cases hl : l = k
        · subst hl
          rw [Function.update_self, Function.update_of_ne (Ne.symm hll')]
          have h := hcop hll'
          simp only [Function.onFun, hc] at h
          exact Nat.Coprime.coprime_mul_right h
        · by_cases hl' : l' = k
          · subst hl'
            rw [Function.update_self, Function.update_of_ne hl]
            have h := hcop hll'
            simp only [Function.onFun, hc] at h
            exact Nat.Coprime.coprime_mul_right_right h
          · rw [Function.update_of_ne hl, Function.update_of_ne hl']
            exact hcop hll'
      · intro l
        by_cases hl : l = k
        · subst hl; simp [b₁, hc1]
        · simp [b₁, Function.update_of_ne hl, hgt l]
      · intro i
        rw [hrep i]
        refine Finset.prod_congr rfl fun l _ => ?_
        by_cases hl : l = k
        · subst hl
          simp only [b₁, E₁, Function.update_self, ite_true, hc]
          rw [pow_mul, sq, mul_pow]
        · simp [b₁, E₁, hl]
    · push Not at hsq
      exact ⟨b, E, hcop, hgt, hsq, hrep⟩

/-! ### Signs and exponent vectors -/

/-- The `𝔽₂`-row of `D_i = (-1)^{s_i} ∏_k b_k^{E_{ik}}`: the sign bit and the exponents mod `2`. -/
def testRow {r m : ℕ} (s : Fin r → ZMod 2) (E : Fin r → Fin m → ℕ) (i : Fin r) :
    Option (Fin m) → ZMod 2
  | none => s i
  | some k => (E i k : ZMod 2)

theorem neg_one_pow_mul_isSquare_iff {N n : ℕ} (hn : n ≠ 0) :
    IsSquare ((-1 : ℤ) ^ N * n) ↔ Even N ∧ IsSquare n := by
  rcases Nat.even_or_odd N with hN | hN
  · rw [hN.neg_one_pow, one_mul, Int.isSquare_natCast_iff]
    exact ⟨fun h => ⟨hN, h⟩, fun h => h.2⟩
  · rw [hN.neg_one_pow]
    constructor
    · rintro ⟨c, hc⟩
      have h1 : (0 : ℤ) ≤ c * c := mul_self_nonneg c
      have h2 : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      linarith
    · rintro ⟨h, -⟩
      exact absurd h (Nat.not_even_iff_odd.mpr hN)

theorem zmod2_natCast_eq_zero_iff (n : ℕ) : (n : ZMod 2) = 0 ↔ Even n := by
  rw [ZMod.natCast_eq_zero_iff_even]

/-- **The square test for products of the `D_i`.** Over a pairwise coprime base of non-squares,
`∏_i D_i^{v_i}` is a square iff `∑_i v_i row_i = 0` in `𝔽₂^{1+m}`. -/
theorem isSquare_prod_D_iff {r m : ℕ} (b : Fin m → ℕ) (hcop : Pairwise (Function.onFun Nat.Coprime b))
    (hns : ∀ k, ¬ IsSquare (b k)) (s : Fin r → ZMod 2) (E : Fin r → Fin m → ℕ)
    (v : Fin r → ZMod 2) :
    IsSquare (∏ i, ((-1 : ℤ) ^ (s i).val * ∏ k, (b k : ℤ) ^ E i k) ^ (v i).val) ↔
      ∑ i, v i • testRow s E i = 0 := by
  have hb0 : ∀ k, b k ≠ 0 := fun k h => hns k (h ▸ ⟨0, rfl⟩)
  -- regroup the product
  have hprod : ∏ i, ((-1 : ℤ) ^ (s i).val * ∏ k, (b k : ℤ) ^ E i k) ^ (v i).val =
      (-1 : ℤ) ^ (∑ i, (s i).val * (v i).val) *
        ((∏ k, b k ^ (∑ i, E i k * (v i).val) : ℕ) : ℤ) := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, ← Finset.prod_pow, ← pow_mul]
    rw [Finset.prod_pow_eq_pow_sum, Finset.prod_comm, Nat.cast_prod]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Finset.prod_pow_eq_pow_sum, Nat.cast_pow]
  have hne : (∏ k, b k ^ (∑ i, E i k * (v i).val)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hb0 k)
  rw [hprod, neg_one_pow_mul_isSquare_iff hne, isSquare_prod_pow_iff b hcop hns]
  have hval : ∀ a : ZMod 2, ((a.val : ℕ) : ZMod 2) = a := ZMod.natCast_zmod_val
  constructor
  · rintro ⟨hs, he⟩
    funext o
    rw [Finset.sum_apply, Pi.zero_apply]
    cases o with
    | none =>
      have := (zmod2_natCast_eq_zero_iff _).mpr hs
      push_cast [hval] at this
      simpa [testRow, mul_comm] using this
    | some k =>
      have := (zmod2_natCast_eq_zero_iff _).mpr (he k)
      push_cast [hval] at this
      simpa [testRow, mul_comm] using this
  · intro h
    refine ⟨?_, fun k => ?_⟩
    · rw [← zmod2_natCast_eq_zero_iff]
      have := congrFun h none
      rw [Finset.sum_apply] at this
      push_cast [hval]
      simpa [testRow, mul_comm] using this
    · rw [← zmod2_natCast_eq_zero_iff]
      have := congrFun h (some k)
      rw [Finset.sum_apply] at this
      push_cast [hval]
      simpa [testRow, mul_comm] using this

/-- **The independence test of Corollary 6.1.** Let `b_1, …, b_m` be a pairwise coprime base of
non-squares and `D_i = (-1)^{s_i} ∏_k b_k^{E_{ik}}`. Then `D_1, …, D_r` are independent in
`ℚˣ / ℚ^{×2}` iff the rows `(s_i, E_{i·} mod 2)` are linearly independent over `𝔽₂`. -/
theorem cor61_test {r m : ℕ} (b : Fin m → ℕ) (hcop : Pairwise (Function.onFun Nat.Coprime b))
    (hns : ∀ k, ¬ IsSquare (b k)) (s : Fin r → ZMod 2) (E : Fin r → Fin m → ℕ) (D : ℕ → ℚ)
    (hD : ∀ i : Fin r, D (i + 1) = (-1) ^ (s i).val * ∏ k, (b k : ℚ) ^ E i k) :
    SqIndep r D ↔ LinearIndependent (ZMod 2) (testRow s E) := by
  rw [Fintype.linearIndependent_iff]
  have key : ∀ v : Fin r → ZMod 2, IsSquare (∏ i : Fin r, D (i + 1) ^ (v i).val) ↔
      ∑ i, v i • testRow s E i = 0 := by
    intro v
    rw [← isSquare_prod_D_iff b hcop hns s E v, ← Rat.isSquare_intCast_iff]
    simp only [hD]
    push_cast
    rfl
  constructor
  · intro h v hv
    have := h v ((key v).mpr hv)
    exact fun i => congrFun this i
  · intro h v hv
    exact funext (h v ((key v).mp hv))

end GaloisGroups
