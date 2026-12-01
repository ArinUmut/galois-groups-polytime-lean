import GaloisGroups.E2E.OuterSubs.ResolventSizeMain
import GaloisGroups.E2E.OuterSubs.SpecGood

/-!
# The size of the bad set of the two tuple resolvents

The coordinatization clause of the weakened outer contract is required at the primes outside
`badSet R3c R4c`, the union of the prime divisors of the discriminants of the two tuple resolvents
of the separating constants `c3, c4` found by `candsP`. This file bounds `chebSize f (badSet R3c R4c)`
by a fixed polynomial in `B = 2 deg f + polySize f + 2`.

The route is:

* the embeddings `Fin t ↪ Fin n` inject into all functions, so their number is at most `n ^ t`
  (`card_embedding_le_pow`), and the separating constants are at most `4 n ^ 8 + 1`
  (`cands_le_range`);
* the tuple value bound `(t + 1) (c + 1) ^ t 2 ^ (t (s + 1))` is therefore at most `B ^ (5 B)`
  (`tupleValBound_le_pow`);
* the discriminant bound of `ResolventSizeMain`, whose degree is the number of embeddings, is at
  most `2 ^ (15 B ^ 10)` (`discr_natAbs_le_two_pow`);
* the sum of the binary logarithms over the primes of the bad set is at most the square of the
  binary logarithm of the product of the two discriminants (`sum_log_primes_le`), because the
  product of the primes of the set divides that product;
* `30 B ^ 10 ≤ B ^ 11` and `2 ^ (B ^ 11) ≥ |D| + 1` give `log₂ (|D| + 1) ≤ B ^ 11`, and then
  `chebSize f (badSet R3c R4c) ≤ B + B ^ 22 ≤ 23 B ^ 23`.
-/

open Polynomial Finset
open scoped Nat

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.NumberTheoryProg

/-! ### Elementary bounds -/

/-- **There are at most `n ^ t` injective `t`-tuples.** An embedding is in particular a function. -/
theorem card_embedding_le_pow (t n : ℕ) : Fintype.card (Fin t ↪ Fin n) ≤ n ^ t := by
  have hinj : Function.Injective (fun e : Fin t ↪ Fin n => (e : Fin t → Fin n)) := by
    intro e e' h
    exact DFunLike.ext e e' (fun i => congrFun h i)
  calc Fintype.card (Fin t ↪ Fin n)
      ≤ Fintype.card (Fin t → Fin n) := Fintype.card_le_of_injective _ hinj
    _ = n ^ t := by rw [Fintype.card_fun]; simp

/-- Monotonicity of powers in the base and in the exponent at once. -/
theorem pow_le_pow_of_le_of_le {a b m n : ℕ} (hb : 0 < b) (ha : a ≤ b) (hm : m ≤ n) :
    a ^ m ≤ b ^ n :=
  (Nat.pow_le_pow_left ha m).trans (Nat.pow_le_pow_right hb hm)

/-- A power of a power. -/
theorem pow_pow (a m n : ℕ) : (a ^ m) ^ n = a ^ (m * n) :=
  (Nat.pow_mul a m n).symm

/-- A power of a power of a power. -/
theorem pow_pow_pow (a m n k : ℕ) : ((a ^ m) ^ n) ^ k = a ^ (m * n * k) := by
  rw [pow_pow, pow_pow, mul_assoc]

/-- **The tuple value bound is at most `B ^ (5 B)`**, for `B = 2 n + s + 2`, `t ≤ 4` and
`c ≤ 4 n ^ 8 + 1`. -/
theorem tupleValBound_le_pow {n s c t : ℕ} (hn : 3481 < n) (ht : t ≤ 4)
    (hc : c ≤ 4 * n ^ 8 + 1) :
    tupleValBound t s c ≤ (2 * n + s + 2) ^ (5 * (2 * n + s + 2)) := by
  set B := 2 * n + s + 2 with hB
  have hn1 : 1 ≤ n := by omega
  have hB1 : 1 ≤ B := by omega
  have hB2 : 2 ≤ B := by omega
  have hB6 : 6 ≤ B := by omega
  have hB37 : 37 ≤ B := by omega
  have hnB : n ≤ B := by omega
  have htB : t + 1 ≤ B := by omega
  have hc9 : c + 1 ≤ B ^ 9 := by
    have h1 : c + 1 ≤ 4 * n ^ 8 + 2 := by omega
    have h2 : 4 * n ^ 8 + 2 ≤ 6 * n ^ 8 := by
      have h : 1 ≤ n ^ 8 := Nat.one_le_pow 8 n (by omega)
      nlinarith
    have h3 : 6 * n ^ 8 ≤ B * B ^ 8 :=
      Nat.mul_le_mul hB6 (Nat.pow_le_pow_left hnB 8)
    calc c + 1 ≤ 4 * n ^ 8 + 2 := h1
      _ ≤ 6 * n ^ 8 := h2
      _ ≤ B * B ^ 8 := h3
      _ = B ^ 9 := by ring
  have h9t : (c + 1) ^ t ≤ B ^ 36 := by
    calc (c + 1) ^ t ≤ (B ^ 9) ^ t := Nat.pow_le_pow_left hc9 t
      _ = B ^ (9 * t) := by rw [Nat.pow_mul]
      _ ≤ B ^ 36 := Nat.pow_le_pow_right (by omega) (by omega)
  have h2t : 2 ^ (t * (s + 1)) ≤ B ^ (4 * B) := by
    have h1 : t * (s + 1) ≤ 4 * B := by
      have hs : s + 1 ≤ B := by omega
      nlinarith
    calc 2 ^ (t * (s + 1)) ≤ B ^ (t * (s + 1)) := Nat.pow_le_pow_left hB2 _
      _ ≤ B ^ (4 * B) := Nat.pow_le_pow_right (by omega) h1
  rw [tupleValBound]
  calc (t + 1) * (c + 1) ^ t * 2 ^ (t * (s + 1))
      ≤ B * B ^ 36 * B ^ (4 * B) := Nat.mul_le_mul (Nat.mul_le_mul htB h9t) h2t
    _ = B ^ (37 + 4 * B) := by
        rw [← pow_succ', ← Nat.pow_add]
    _ ≤ B ^ (5 * B) := Nat.pow_le_pow_right (by omega) (by omega)

/-- **The discriminant of one tuple resolvent.** If `M` bounds the number of tuples, `N` the tuple
values and `B` is at least `2`, then the discriminant is at most `2 ^ (15 B ^ 10)`. -/
theorem discr_natAbs_le_two_pow {M N D B : ℕ} (hB : 2 ≤ B) (hM : M ≤ B ^ 4) (hM1 : 1 ≤ M)
    (hN : N ≤ B ^ (5 * B))
    (hD : D ≤
      (M + (M - 1))! * (M * (2 * N) ^ M) ^ (M + (M - 1))) :
    D ≤ 2 ^ (15 * B ^ 10) := by
  have hB1 : 1 ≤ B := by omega
  have hB5 : 4 ≤ B ^ 5 := by
    have h : 2 ^ 5 ≤ B ^ 5 := Nat.pow_le_pow_left hB 5
    norm_num at h ⊢
    omega
  have he : M + (M - 1) ≤ 2 * M := by omega
  have h2M : 2 * M ≤ 2 * B ^ 4 := by omega
  have h2B : 2 * B ^ 4 ≤ B ^ 5 := by
    have h : B ^ 5 = B * B ^ 4 := by
      rw [show (5 : ℕ) = 4 + 1 by norm_num, pow_succ']
    rw [h]
    exact Nat.mul_le_mul_right _ hB
  have hfac : (M + (M - 1))! ≤ B ^ (10 * B ^ 4) := by
    calc (M + (M - 1))! ≤ (M + (M - 1)) ^ (M + (M - 1)) := Nat.factorial_le_pow _
      _ ≤ (2 * M) ^ (M + (M - 1)) := Nat.pow_le_pow_left he _
      _ ≤ (2 * M) ^ (2 * M) := Nat.pow_le_pow_right (by omega) he
      _ ≤ (2 * B ^ 4) ^ (2 * M) := Nat.pow_le_pow_left h2M _
      _ ≤ (2 * B ^ 4) ^ (2 * B ^ 4) := Nat.pow_le_pow_right (by omega) h2M
      _ ≤ (B ^ 5) ^ (2 * B ^ 4) := Nat.pow_le_pow_left h2B _
      _ = B ^ (5 * (2 * B ^ 4)) := pow_pow B 5 (2 * B ^ 4)
      _ = B ^ (10 * B ^ 4) := by congr 1; ring
  have h2N : 2 * N ≤ B ^ (6 * B) := by
    calc 2 * N ≤ 2 * B ^ (5 * B) := Nat.mul_le_mul_left 2 hN
      _ ≤ B * B ^ (5 * B) := Nat.mul_le_mul_right _ hB
      _ = B ^ (5 * B + 1) := by rw [← pow_succ']
      _ ≤ B ^ (6 * B) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow : (2 * N) ^ M ≤ B ^ (6 * B ^ 5) := by
    have h6BM : 6 * B * M ≤ 6 * B ^ 5 := by
      calc 6 * B * M ≤ 6 * B * B ^ 4 := Nat.mul_le_mul_left (6 * B) hM
        _ = 6 * B ^ 5 := by
            rw [show (5 : ℕ) = 4 + 1 by norm_num, pow_succ']
            ring
    calc (2 * N) ^ M ≤ (B ^ (6 * B)) ^ M := Nat.pow_le_pow_left h2N M
      _ = B ^ (6 * B * M) := pow_pow B (6 * B) M
      _ ≤ B ^ (6 * B ^ 5) := Nat.pow_le_pow_right (by omega) h6BM
  have hMN : M * (2 * N) ^ M ≤ B ^ (7 * B ^ 5) := by
    calc M * (2 * N) ^ M ≤ B ^ 4 * B ^ (6 * B ^ 5) := Nat.mul_le_mul hM hpow
      _ = B ^ (4 + 6 * B ^ 5) := by rw [← Nat.pow_add]
      _ ≤ B ^ (7 * B ^ 5) := Nat.pow_le_pow_right (by omega) (by omega)
  have hbig : (M * (2 * N) ^ M) ^ (M + (M - 1)) ≤ B ^ (14 * B ^ 9) := by
    calc (M * (2 * N) ^ M) ^ (M + (M - 1))
        ≤ (B ^ (7 * B ^ 5)) ^ (M + (M - 1)) := Nat.pow_le_pow_left hMN _
      _ ≤ (B ^ (7 * B ^ 5)) ^ (2 * B ^ 4) := Nat.pow_le_pow_right (by positivity) (by omega)
      _ = B ^ (7 * B ^ 5 * (2 * B ^ 4)) := pow_pow B (7 * B ^ 5) (2 * B ^ 4)
      _ = B ^ (14 * B ^ 9) := by congr 1; ring
  have h10B : 10 * B ^ 4 ≤ B ^ 9 := by
    have h10 : 10 ≤ B ^ 5 := by
      have h : 2 ^ 5 ≤ B ^ 5 := Nat.pow_le_pow_left hB 5
      norm_num at h ⊢
      omega
    calc 10 * B ^ 4 ≤ B ^ 5 * B ^ 4 := Nat.mul_le_mul_right _ h10
      _ = B ^ 9 := by rw [← Nat.pow_add]
  calc D ≤ (M + (M - 1))! * (M * (2 * N) ^ M) ^ (M + (M - 1)) := hD
    _ ≤ B ^ (10 * B ^ 4) * B ^ (14 * B ^ 9) := Nat.mul_le_mul hfac hbig
    _ = B ^ (10 * B ^ 4 + 14 * B ^ 9) := by rw [← Nat.pow_add]
    _ ≤ B ^ (15 * B ^ 9) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ 2 ^ (15 * B ^ 10) := by
        have hBle : B ≤ 2 ^ B := Nat.le_of_lt Nat.lt_two_pow_self
        calc B ^ (15 * B ^ 9) ≤ (2 ^ B) ^ (15 * B ^ 9) := Nat.pow_le_pow_left hBle _
          _ = 2 ^ (B * (15 * B ^ 9)) := by rw [pow_pow]
          _ = 2 ^ (15 * B ^ 10) := by congr 1; ring

/-- **The binary logarithms of the primes of a set dividing `D`.** If `S` is a set of primes, each
dividing the nonzero `D`, then `∑_{s ∈ S} log₂ (s + 1) ≤ (log₂ (D + 1)) ^ 2`. -/
theorem sum_log_primes_le {S : Finset ℕ} {D : ℕ} (hD : D ≠ 0)
    (hprime : ∀ s ∈ S, s.Prime) (hdvd : ∀ s ∈ S, s ∣ D) :
    S.sum (fun s => Nat.log 2 (s + 1)) ≤ (Nat.log 2 (D + 1)) ^ 2 := by
  have hDpos : 0 < D := Nat.pos_of_ne_zero hD
  have hsub : S ⊆ D.primeFactors := by
    intro s hs
    rw [Nat.mem_primeFactors]
    exact ⟨hprime s hs, hdvd s hs, hD⟩
  have hprod : S.prod (fun s => s) ∣ D := by
    have h1 : S.prod (fun s => s) ∣ D.primeFactors.prod (fun s => s) :=
      Finset.prod_dvd_prod_of_subset S D.primeFactors (fun s => s) hsub
    exact h1.trans (Nat.prod_primeFactors_dvd D)
  have h2card : 2 ^ S.card ≤ D := by
    have h1 : 2 ^ S.card ≤ S.prod (fun s => s) :=
      Finset.pow_card_le_prod S (fun s => s) 2 (fun s hs => (hprime s hs).two_le)
    exact h1.trans (Nat.le_of_dvd hDpos hprod)
  have hcard : S.card ≤ Nat.log 2 (D + 1) := by
    have h1 : S.card ≤ Nat.log 2 D := Nat.le_log_of_pow_le (by norm_num) h2card
    exact h1.trans (Nat.log_mono_right (Nat.le_succ D))
  calc S.sum (fun s => Nat.log 2 (s + 1))
      ≤ S.sum (fun _ => Nat.log 2 (D + 1)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply Nat.log_mono_right
        have hsD : s ≤ D := Nat.le_of_dvd hDpos (hdvd s hs)
        omega
    _ = S.card * Nat.log 2 (D + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ Nat.log 2 (D + 1) * Nat.log 2 (D + 1) := Nat.mul_le_mul_right _ hcard
    _ = (Nat.log 2 (D + 1)) ^ 2 := by ring

/-! ### The main bound -/

/-- **The numeric core.** If two nonzero numbers have discriminants at most `2 ^ (15 B ^ 10)` and
`B ≥ 30`, then the binary logarithms of the primes dividing their product contribute at most
`B ^ 22`, and the total is at most `23 B ^ 23`. -/
theorem badSet_sum_le {D3 D4 B : ℕ} (hB : 30 ≤ B) (hD3 : D3 ≠ 0) (hD4 : D4 ≠ 0)
    (hb3 : D3 ≤ 2 ^ (15 * B ^ 10)) (hb4 : D4 ≤ 2 ^ (15 * B ^ 10)) :
    B + ((D3.primeFactors ∪ D4.primeFactors).sum fun x => Nat.log 2 (x + 1)) ≤ 23 * B ^ 23 := by
  have hB2 : 2 ≤ B := by omega
  have hDne : D3 * D4 ≠ 0 := mul_ne_zero hD3 hD4
  have hDprod : D3 * D4 ≤ 2 ^ (B ^ 11) := by
    have h30 : 30 * B ^ 10 ≤ B ^ 11 := by
      have h : B ^ 11 = B ^ 10 * B := by
        rw [show (11 : ℕ) = 10 + 1 by norm_num, pow_succ]
      rw [h]
      calc 30 * B ^ 10 = B ^ 10 * 30 := Nat.mul_comm _ _
        _ ≤ B ^ 10 * B := Nat.mul_le_mul_left _ hB
    calc D3 * D4 ≤ 2 ^ (15 * B ^ 10) * 2 ^ (15 * B ^ 10) := Nat.mul_le_mul hb3 hb4
      _ = 2 ^ (15 * B ^ 10 + 15 * B ^ 10) := by rw [← Nat.pow_add]
      _ = 2 ^ (30 * B ^ 10) := by congr 1; omega
      _ ≤ 2 ^ (B ^ 11) := Nat.pow_le_pow_right (by norm_num) h30
  have hlog : Nat.log 2 (D3 * D4 + 1) ≤ B ^ 11 := by
    have hlt : D3 * D4 + 1 < 2 ^ (B ^ 11 + 1) := by
      have h1 : D3 * D4 + 1 ≤ 2 ^ (B ^ 11) + 1 := Nat.add_le_add_right hDprod 1
      have h2 : 2 ^ (B ^ 11) + 1 < 2 ^ (B ^ 11) + 2 ^ (B ^ 11) := by
        have hpos : 2 ≤ 2 ^ (B ^ 11) := by
          calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ (B ^ 11) :=
                Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow 11 B (by omega))
        omega
      have h3 : 2 ^ (B ^ 11) + 2 ^ (B ^ 11) = 2 ^ (B ^ 11 + 1) := by
        rw [pow_succ']
        ring
      exact lt_of_le_of_lt h1 (h2.trans_eq h3)
    have h1 := (Nat.log_lt_iff_lt_pow (b := 2) (by norm_num)
      (x := B ^ 11 + 1) (y := D3 * D4 + 1) (by omega)).2 hlt
    exact Nat.lt_succ_iff.1 h1
  have hSsub : ∀ s ∈ D3.primeFactors ∪ D4.primeFactors, s.Prime ∧ s ∣ D3 * D4 := by
    intro s hs
    rw [Finset.mem_union] at hs
    rcases hs with h | h
    · obtain ⟨hp, hdvd, -⟩ := Nat.mem_primeFactors.1 h
      exact ⟨hp, hdvd.trans (dvd_mul_right _ _)⟩
    · obtain ⟨hp, hdvd, -⟩ := Nat.mem_primeFactors.1 h
      exact ⟨hp, hdvd.trans (dvd_mul_left _ _)⟩
  have hsum : (D3.primeFactors ∪ D4.primeFactors).sum (fun s => Nat.log 2 (s + 1)) ≤ B ^ 22 := by
    calc (D3.primeFactors ∪ D4.primeFactors).sum (fun s => Nat.log 2 (s + 1))
        ≤ (Nat.log 2 (D3 * D4 + 1)) ^ 2 :=
          sum_log_primes_le hDne (fun s hs => (hSsub s hs).1) (fun s hs => (hSsub s hs).2)
      _ ≤ (B ^ 11) ^ 2 := Nat.pow_le_pow_left hlog 2
      _ = B ^ 22 := pow_pow B 11 2
  calc B + (D3.primeFactors ∪ D4.primeFactors).sum (fun s => Nat.log 2 (s + 1))
      ≤ B + B ^ 22 := Nat.add_le_add_left hsum B
    _ ≤ B ^ 22 + B ^ 22 := by
        have hBle : B ≤ B ^ 22 := by
          calc B = B ^ 1 := (pow_one B).symm
            _ ≤ B ^ 22 := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    _ = 2 * B ^ 22 := by ring
    _ ≤ 23 * B ^ 23 := by
        have h : B ^ 23 = B ^ 22 * B := by
          rw [show (23 : ℕ) = 22 + 1 by norm_num, pow_succ]
        rw [h]
        calc 2 * B ^ 22 ≤ 23 * B ^ 22 := Nat.mul_le_mul_right _ (by norm_num)
          _ ≤ 23 * (B ^ 22 * B) := by
              apply Nat.mul_le_mul_left
              calc B ^ 22 = B ^ 22 * 1 := (mul_one _).symm
                _ ≤ B ^ 22 * B := Nat.mul_le_mul_left _ (by omega)

/-- **The final gluing step**: `chebSize` is the base `B` plus the sum. -/
theorem chebSize_glue {n s B T : ℕ} (hB : B = 2 * n + s + 2)
    (h : B + T ≤ 23 * B ^ 23) :
    2 * n + s + T + 2 ≤ 23 * B ^ 23 := by
  omega

set_option maxHeartbeats 400000 in
/-- **The size of the bad set is polynomial in `B = 2 deg f + polySize f + 2`.** Each of the two
discriminants is at most `2 ^ (15 B ^ 10)` in absolute value, so their product is at most
`2 ^ (B ^ 11)`, the set of its prime divisors has at most `B ^ 11` elements and contributes at most
`B ^ 22` to `chebSize`. -/
theorem chebSize_badSet_le {O : GOracle} {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hO : Level0Spec O) (hg : GoodInput f a ℓ) (h45 : Prop45Hyp f ℓ)
    {c3 c4 : ℕ}
    (hc3 : ((candsP f a 3).run O).find? (fun q => q.2) = some (c3, true))
    (hc4 : ((candsP f a 4).run O).find? (fun q => q.2) = some (c4, true))
    {R3c R4c : ℤ[X]}
    (hR3 : (symPolySLPP f a ((tupleList 3 f.natDegree).map (tupleSLP c3))).run O = R3c)
    (hR4 : (symPolySLPP f a ((tupleList 4 f.natDegree).map (tupleSLP c4))).run O = R4c) :
    chebSize f (badSet R3c R4c) ≤ 23 * (2 * f.natDegree + polySize f + 2) ^ 23 := by
  classical
  have hn : 3481 < f.natDegree := h45.2.2.1
  have hn3 : 3 ≤ f.natDegree := by omega
  have hn4 : 4 ≤ f.natDegree := by omega
  set B : ℕ := 2 * f.natDegree + polySize f + 2 with hB
  have hB2 : 2 ≤ B := by omega
  have hB30 : 30 ≤ B := by omega
  have hnB : f.natDegree ≤ B := by omega
  -- the number of tuples
  have hM3 : Fintype.card (Fin 3 ↪ Fin f.natDegree) ≤ B ^ 4 := by
    calc Fintype.card (Fin 3 ↪ Fin f.natDegree) ≤ f.natDegree ^ 3 :=
          card_embedding_le_pow 3 f.natDegree
      _ ≤ B ^ 3 := Nat.pow_le_pow_left hnB 3
      _ ≤ B ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hM4 : Fintype.card (Fin 4 ↪ Fin f.natDegree) ≤ B ^ 4 := by
    calc Fintype.card (Fin 4 ↪ Fin f.natDegree) ≤ f.natDegree ^ 4 :=
          card_embedding_le_pow 4 f.natDegree
      _ ≤ B ^ 4 := Nat.pow_le_pow_left hnB 4
  have hM3pos : 1 ≤ Fintype.card (Fin 3 ↪ Fin f.natDegree) :=
    Fintype.card_pos_iff.2 ⟨Fin.castLEEmb hn3⟩
  have hM4pos : 1 ≤ Fintype.card (Fin 4 ↪ Fin f.natDegree) :=
    Fintype.card_pos_iff.2 ⟨Fin.castLEEmb hn4⟩
  -- the range of the separating constants
  have hc3le : c3 ≤ 4 * f.natDegree ^ 8 + 1 := by
    have h := cands_le_range (O := O) (f := f) (a := a) (t := 3) (c := c3) hc3
    rw [length_tupleList] at h
    have hcard := card_embedding_le_pow 3 f.natDegree
    have hsq : (Fintype.card (Fin 3 ↪ Fin f.natDegree)) ^ 2 ≤ f.natDegree ^ 6 := by
      calc (Fintype.card (Fin 3 ↪ Fin f.natDegree)) ^ 2 ≤ (f.natDegree ^ 3) ^ 2 :=
            Nat.pow_le_pow_left hcard 2
        _ = f.natDegree ^ 6 := by ring
    have h36 : 3 * (Fintype.card (Fin 3 ↪ Fin f.natDegree)) ^ 2 ≤ 3 * f.natDegree ^ 6 :=
      Nat.mul_le_mul_left 3 hsq
    have h68 : 3 * f.natDegree ^ 6 ≤ 4 * f.natDegree ^ 8 := by
      have hpow : f.natDegree ^ 8 = f.natDegree ^ 6 * f.natDegree ^ 2 := by ring
      rw [hpow]
      have h2 : 1 ≤ f.natDegree ^ 2 := Nat.one_le_pow 2 f.natDegree (by omega)
      nlinarith
    omega
  have hc4le : c4 ≤ 4 * f.natDegree ^ 8 + 1 := by
    have h := cands_le_range (O := O) (f := f) (a := a) (t := 4) (c := c4) hc4
    rw [length_tupleList] at h
    have hcard := card_embedding_le_pow 4 f.natDegree
    have hsq : (Fintype.card (Fin 4 ↪ Fin f.natDegree)) ^ 2 ≤ f.natDegree ^ 8 := by
      calc (Fintype.card (Fin 4 ↪ Fin f.natDegree)) ^ 2 ≤ (f.natDegree ^ 4) ^ 2 :=
            Nat.pow_le_pow_left hcard 2
        _ = f.natDegree ^ 8 := by ring
    have h48 : 4 * (Fintype.card (Fin 4 ↪ Fin f.natDegree)) ^ 2 ≤ 4 * f.natDegree ^ 8 :=
      Nat.mul_le_mul_left 4 hsq
    omega
  -- the tuple value bounds
  have hN3 : tupleValBound 3 (polySize f) c3 ≤ B ^ (5 * B) := by
    have := tupleValBound_le_pow (n := f.natDegree) (s := polySize f) (c := c3) (t := 3)
      hn (by norm_num) hc3le
    rwa [← hB] at this
  have hN4 : tupleValBound 4 (polySize f) c4 ≤ B ^ (5 * B) := by
    have := tupleValBound_le_pow (n := f.natDegree) (s := polySize f) (c := c4) (t := 4)
      hn (by norm_num) hc4le
    rwa [← hB] at this
  -- the discriminant bounds, one resolvent at a time
  have hD3 : R3c.discr.natAbs ≤ 2 ^ (15 * B ^ 10) := by
    obtain ⟨-, hRsplit3⟩ := resolvent_spec (t := 3) hO hg c3 hR3
    have hdeg3 : R3c.natDegree = Fintype.card (Fin 3 ↪ Fin f.natDegree) :=
      resolvent_natDegree c3 hRsplit3
    have hbound := resolvent_discr_natAbs_le (t := 3) hO hg (by norm_num : 1 ≤ 3) hR3
    rw [hdeg3] at hbound
    exact discr_natAbs_le_two_pow hB2 hM3 hM3pos hN3 hbound
  have hD4 : R4c.discr.natAbs ≤ 2 ^ (15 * B ^ 10) := by
    obtain ⟨-, hRsplit4⟩ := resolvent_spec (t := 4) hO hg c4 hR4
    have hdeg4 : R4c.natDegree = Fintype.card (Fin 4 ↪ Fin f.natDegree) :=
      resolvent_natDegree c4 hRsplit4
    have hbound := resolvent_discr_natAbs_le (t := 4) hO hg (by norm_num : 1 ≤ 4) hR4
    rw [hdeg4] at hbound
    exact discr_natAbs_le_two_pow hB2 hM4 hM4pos hN4 hbound
  -- the product of the two discriminants
  have hd3 : R3c.discr ≠ 0 :=
    resolvent_discr_ne_zero hO hg hn3 hR3 (cands_injective hO hg hc3)
  have hd4 : R4c.discr ≠ 0 :=
    resolvent_discr_ne_zero hO hg hn4 hR4 (cands_injective hO hg hc4)
  have hmain := badSet_sum_le hB30 (Int.natAbs_ne_zero.2 hd3) (Int.natAbs_ne_zero.2 hd4) hD3 hD4
  rw [chebSize, badSet]
  exact chebSize_glue hB hmain

end GaloisGroups.E2E.OuterSubs
