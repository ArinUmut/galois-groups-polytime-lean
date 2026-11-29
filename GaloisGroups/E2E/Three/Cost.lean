import Mathlib
import GaloisGroups.E2E.Three.AlgA3

/-!
# Cost of Algorithm 4.3 and the contract `A3BranchSpec`

* `algA3_cost_le`: the cost of `algA3` is at most the sum of the costs of its subroutine calls
  (stabilizer orbits for `t = 1, 2, 3`, orbits on `4`-tuples, the giant test, Landau with `b = n!`
  when `n ≤ 24` and with `b = n⁴`) and `(2n + (n-3)² + n³)` primitive steps.
* `algA3_cost`: from the polynomial cost bounds of the subroutines, `cost ≤ K (s + 2)^K` with
  `s = inSize f a` (`n < s`, so `n^t ≤ (s+2)^t`, and `n! ≤ 24!` when `n ≤ 24`).
* `a3BranchSpec_proof`: **the contract `A3BranchSpec`** (Theorem A3), from the WP-1 contracts
  `StabOrbitsSpec`, `ResolventTupleOrbitsSpec`, `GiantTestSpec`, `LandauLabSpec` and `HeringEven`.
-/

namespace GaloisGroups.E2E

open Polynomial Equiv MulAction

section Cost

variable {stab : (f : ℤ[X]) → List (ℚ × ℚ) → ℕ → GProg (List (List ℕ))}
  {tup : (f : ℤ[X]) → List (ℚ × ℚ) → (t : ℕ) → GProg (List (List (Fin t ↪ Fin f.natDegree)))}
  {giant : (f : ℤ[X]) → List (ℚ × ℚ) → GProg (Bool × Bool)}
  {landau : (f : ℤ[X]) → List (ℚ × ℚ) → ℕ → GProg (Option (List (Perm (Fin f.natDegree))))}
  (O : GOracle)

theorem step4_cost_le (f : ℤ[X]) (a : List (ℚ × ℚ)) (z₀ z₁ z₂ w₀ : Fin f.natDegree) :
    (step4 tup landau f a z₀ z₁ z₂ w₀).cost O ≤ (tup f a 4).cost O +
      f.natDegree * (f.natDegree * f.natDegree) * O.cost (.prim .step) +
      (landau f a (f.natDegree ^ 4)).cost O := by
  unfold step4
  simp only [Prog.cost_bind, cost_stepAll, length_allTriples]
  split_ifs
  · simp only [Prog.cost_pure']
    omega
  · omega

theorem step34_cost_le (f : ℤ[X]) (a : List (ℚ × ℚ)) (h3 : 3 ≤ f.natDegree) :
    (step34 stab tup landau f a h3).cost O ≤ (stab f a 3).cost O +
      (f.natDegree - 3) * ((f.natDegree - 3) * O.cost (.prim .step)) + (tup f a 4).cost O +
      f.natDegree * (f.natDegree * f.natDegree) * O.cost (.prim .step) +
      (landau f a (f.natDegree ^ 4)).cost O := by
  unfold step34
  simp only [Prog.cost_bind]
  have hm := Prog.cost_mapM_le O (c := (f.natDegree - 3) * O.cost (.prim .step))
    (fun i => stepAll (List.range' 3 (f.natDegree - 3)) (fixedTest ((stab f a 3).run O) i))
    (List.range' 3 (f.natDegree - 3)) (fun x _ => by rw [cost_stepAll, List.length_range'])
  rw [List.length_range'] at hm
  split_ifs
  · have := step4_cost_le O (tup := tup) (landau := landau) f a ⟨0, by omega⟩ ⟨1, by omega⟩
      ⟨2, by omega⟩ (toFinMod f.natDegree (by omega)
        ((selectFlags (List.range' 3 (f.natDegree - 3))
          ((List.mapM (fun i => stepAll (List.range' 3 (f.natDegree - 3))
            (fixedTest ((stab f a 3).run O) i)) (List.range' 3 (f.natDegree - 3))).run O)).headD 0))
    omega
  · omega

/-- The cost of `algA3` is bounded by the costs of its subroutine calls and the local steps. -/
theorem algA3_cost_le (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    (algA3 stab tup giant landau f a).cost O ≤ (stab f a 1).cost O + (stab f a 2).cost O +
      f.natDegree * O.cost (.prim .step) + f.natDegree * O.cost (.prim .step) +
      (if f.natDegree ≤ 24 then (landau f a f.natDegree.factorial).cost O else 0) +
      (giant f a).cost O + (stab f a 3).cost O +
      (f.natDegree - 3) * ((f.natDegree - 3) * O.cost (.prim .step)) + (tup f a 4).cost O +
      f.natDegree * (f.natDegree * f.natDegree) * O.cost (.prim .step) +
      (landau f a (f.natDegree ^ 4)).cost O := by
  unfold algA3
  by_cases h3 : f.natDegree < 3
  · rw [dif_pos h3, if_pos (by omega)]
    omega
  rw [dif_neg h3]
  simp only [Prog.cost_bind, cost_stepAll, List.length_range]
  by_cases h24 : f.natDegree ≤ 24
  · rw [if_pos h24, if_pos h24]
    split_ifs
    · omega
    · simp only [Prog.cost_pure']
      omega
  · rw [if_neg h24, if_neg h24]
    split_ifs with hb
    · simp only [Prog.cost_bind]
      split_ifs with hg'
      · simp only [Prog.cost_pure']
        omega
      · have := step34_cost_le O (stab := stab) (tup := tup) (landau := landau) f a (by omega)
        omega
    · simp only [Prog.cost_pure']
      omega

theorem natDegree_lt_inSize (f : ℤ[X]) (a : List (ℚ × ℚ)) : f.natDegree < inSize f a := by
  unfold inSize polySize
  have h : ∑ _i ∈ Finset.range (f.natDegree + 1), 1 ≤
      ∑ i ∈ Finset.range (f.natDegree + 1), bitLen (f.coeff i) :=
    Finset.sum_le_sum fun i _ => by unfold bitLen; omega
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h
  omega

theorem add_le_pow_succ {n X t : ℕ} (hX : 2 ≤ X) (hn : n ≤ X) (ht : 1 ≤ t) :
    n ^ t + X ≤ X ^ (t + 1) := by
  have h1 : n ^ t ≤ X ^ t := Nat.pow_le_pow_left hn t
  have h2 : X ≤ X ^ t := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ t := Nat.pow_le_pow_right (by omega) ht
  calc n ^ t + X ≤ 2 * X ^ t := by omega
    _ ≤ X * X ^ t := Nat.mul_le_mul_right _ hX
    _ = X ^ (t + 1) := by ring

theorem bound_pow {c K B X e E : ℕ} (hX : 1 ≤ X) (hc : c ≤ K * B ^ K) (hB : B ≤ X ^ e)
    (hE : e * K ≤ E) : c ≤ K * X ^ E := by
  refine hc.trans (Nat.mul_le_mul_left _ ?_)
  calc B ^ K ≤ (X ^ e) ^ K := Nat.pow_le_pow_left hB K
    _ = X ^ (e * K) := by rw [← pow_mul]
    _ ≤ X ^ E := Nat.pow_le_pow_right hX hE

/-- **Running time of Algorithm 4.3**: polynomial in the input size. -/
theorem algA3_cost
    (cst : ∀ t : ℕ, ∃ K : ℕ, ∀ f a, (stab f a t).cost O ≤
      K * (f.natDegree ^ t + inSize f a + 2) ^ K)
    (ctu : ∀ t : ℕ, ∃ K : ℕ, ∀ f a, (tup f a t).cost O ≤
      K * (f.natDegree ^ t + inSize f a + 2) ^ K)
    (cgi : ∃ K : ℕ, ∀ f a, (giant f a).cost O ≤ K * (f.natDegree + inSize f a + 2) ^ K)
    (cla : ∃ K : ℕ, ∀ f a b, (landau f a b).cost O ≤ K * (b + inSize f a + 2) ^ K) :
    ∃ K : ℕ, ∀ f a, (algA3 stab tup giant landau f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K1, h1⟩ := cst 1
  obtain ⟨K2, h2⟩ := cst 2
  obtain ⟨K3, h3⟩ := cst 3
  obtain ⟨K4, h4⟩ := ctu 4
  obtain ⟨Kg, hg⟩ := cgi
  obtain ⟨Kl, hl⟩ := cla
  set c := O.cost (.prim .step) with hc
  set C := Nat.factorial 24
  set E := 5 * (K1 + K2 + K3 + K4 + Kg + Kl) + 3
  set M := K1 + K2 + K3 + K4 + Kg + Kl * C ^ Kl + Kl + 4 * c
  refine ⟨M + E, fun f a => ?_⟩
  set X := inSize f a + 2
  set n := f.natDegree with hn
  have hnX : n + 3 ≤ X := by have := natDegree_lt_inSize f a; omega
  have hX2 : 2 ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hpE : ∀ e, e ≤ E → X ^ e ≤ X ^ E := fun e he => Nat.pow_le_pow_right hX1 he
  have hnle : n ≤ X := by omega
  have b1 : (stab f a 1).cost O ≤ K1 * X ^ E :=
    bound_pow (e := 2) hX1 (h1 f a)
      (by have := add_le_pow_succ hX2 hnle (show 1 ≤ 1 by norm_num); omega) (by omega)
  have b2 : (stab f a 2).cost O ≤ K2 * X ^ E :=
    bound_pow (e := 3) hX1 (h2 f a)
      (by have := add_le_pow_succ hX2 hnle (show 1 ≤ 2 by norm_num); omega) (by omega)
  have b3 : (stab f a 3).cost O ≤ K3 * X ^ E :=
    bound_pow (e := 4) hX1 (h3 f a)
      (by have := add_le_pow_succ hX2 hnle (show 1 ≤ 3 by norm_num); omega) (by omega)
  have b4 : (tup f a 4).cost O ≤ K4 * X ^ E :=
    bound_pow (e := 5) hX1 (h4 f a)
      (by have := add_le_pow_succ hX2 hnle (show 1 ≤ 4 by norm_num); omega) (by omega)
  have bg : (giant f a).cost O ≤ Kg * X ^ E :=
    bound_pow (e := 2) hX1 (hg f a) (by
      have := add_le_pow_succ hX2 hnle (show 1 ≤ 1 by norm_num)
      simp only [pow_one] at this
      omega) (by omega)
  have bl4 : (landau f a (n ^ 4)).cost O ≤ Kl * X ^ E :=
    bound_pow (e := 5) hX1 (hl f a _)
      (by have := add_le_pow_succ hX2 hnle (show 1 ≤ 4 by norm_num); omega) (by omega)
  have blf : (if n ≤ 24 then (landau f a n.factorial).cost O else 0) ≤ Kl * C ^ Kl * X ^ E := by
    split_ifs with h24
    · have hfac : n.factorial ≤ C := Nat.factorial_le h24
      have hC1 : 1 ≤ C := Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
      calc (landau f a n.factorial).cost O ≤ Kl * (n.factorial + inSize f a + 2) ^ Kl := hl f a _
        _ ≤ Kl * (C * X) ^ Kl := by
            refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ Kl)
            have hC2 : 2 ≤ C := Nat.one_lt_factorial.2 (by norm_num)
            have hCX : C + X ≤ C * X := by nlinarith
            show n.factorial + inSize f a + 2 ≤ C * X
            omega
        _ = Kl * C ^ Kl * X ^ Kl := by rw [mul_pow, mul_assoc]
        _ ≤ Kl * C ^ Kl * X ^ E := Nat.mul_le_mul_left _ (hpE _ (by omega))
    · exact Nat.zero_le _
  have bst : n * c + n * c + (n - 3) * ((n - 3) * c) + n * (n * n) * c ≤ 4 * c * X ^ E := by
    have hX3 : X ^ 3 ≤ X ^ E := hpE 3 (by omega)
    have hn3 : n * (n * n) ≤ X ^ 3 := by
      calc n * (n * n) = n ^ 3 := by ring
        _ ≤ X ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hn2 : (n - 3) * (n - 3) ≤ X ^ 3 := by
      calc (n - 3) * (n - 3) ≤ X * (X * X) := by
            have : n - 3 ≤ X := by omega
            have h1 : (n - 3) * (n - 3) ≤ X * X := Nat.mul_le_mul this this
            have h2 : X * X ≤ X * (X * X) := Nat.le_mul_of_pos_left _ (by omega)
            omega
        _ = X ^ 3 := by ring
    have hn1 : 2 * n ≤ 2 * X ^ 3 := by
      have : n ≤ X ^ 3 := by
        calc n ≤ X := by omega
          _ = X ^ 1 := (pow_one X).symm
          _ ≤ X ^ 3 := Nat.pow_le_pow_right hX1 (by norm_num)
      omega
    calc n * c + n * c + (n - 3) * ((n - 3) * c) + n * (n * n) * c
        = (2 * n + (n - 3) * (n - 3) + n * (n * n)) * c := by ring
      _ ≤ (4 * X ^ 3) * c := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (4 * X ^ E) * c := Nat.mul_le_mul_right _ (by omega)
      _ = 4 * c * X ^ E := by ring
  have hmain : (algA3 stab tup giant landau f a).cost O ≤ (stab f a 1).cost O +
      (stab f a 2).cost O + n * c + n * c +
      (if n ≤ 24 then (landau f a n.factorial).cost O else 0) + (giant f a).cost O +
      (stab f a 3).cost O + (n - 3) * ((n - 3) * c) + (tup f a 4).cost O + n * (n * n) * c +
      (landau f a (n ^ 4)).cost O :=
    algA3_cost_le O (stab := stab) (tup := tup) (giant := giant) (landau := landau) f a
  have hM : (algA3 stab tup giant landau f a).cost O ≤ M * X ^ E := by
    have : M * X ^ E = K1 * X ^ E + K2 * X ^ E + K3 * X ^ E + K4 * X ^ E + Kg * X ^ E +
        Kl * C ^ Kl * X ^ E + Kl * X ^ E + 4 * c * X ^ E := by ring
    rw [this]
    omega
  calc (algA3 stab tup giant landau f a).cost O ≤ M * X ^ E := hM
    _ ≤ (M + E) * X ^ (M + E) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hX1 (by omega))

end Cost

/-- **Theorem A3, the contract `A3BranchSpec`** (WP-3): from the WP-1 contracts and Hering's theorem
in characteristic 2. -/
theorem a3BranchSpec_proof (hS : StabOrbitsSpec) (hR : ResolventTupleOrbitsSpec)
    (hGi : GiantTestSpec) (hLa : LandauLabSpec) (hH : HeringEven) : A3BranchSpec := by
  obtain ⟨stab, hstab⟩ := hS
  obtain ⟨tup, htup⟩ := hR
  obtain ⟨giant, hgiant⟩ := hGi
  obtain ⟨landau, hlandau⟩ := hLa
  refine ⟨algA3 stab tup giant landau, fun O hO => ⟨fun hLit f a ℓ hgood => ?_, ?_⟩⟩
  · refine algA3_correct (O := O) ?_ ?_ ?_ ?_ hLit hH f a ℓ hgood
    · exact fun f a ℓ t hg ht i j hi hj => ((hstab O hO).1 f a ℓ t hg ht).2.2 i j hi hj
    · exact fun f a ℓ hg x y => ((htup O hO).1 f a ℓ 4 hg).2 x y
    · exact fun f a ℓ hg h8 => (hgiant O hO).1 hLit.sixTransitive f a ℓ hg h8
    · exact fun f a ℓ b hg hb hc => ((hlandau O hO).1 f a ℓ b hg hb).1 hc
  · exact algA3_cost O (hstab O hO).2 (htup O hO).2 (hgiant O hO).2 (hlandau O hO).2

end GaloisGroups.E2E
