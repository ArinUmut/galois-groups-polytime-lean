import GaloisGroups.E2E.NumberTheoryProg.P12SearchSpec

/-!
# Proposition 1.2, E.4: computing the quintic by CRT

From three primes `ℓ₁, ℓ₂, ℓ₃` with roots `r_j` of `h mod ℓ_j`, an integer polynomial `q₂` that is a
monic irreducible quintic modulo `ℓ₂` and `u` a monic irreducible quadratic modulo `ℓ₃` (the answers
of `finiteField`, [Sho90]), the program computes `A = X^5 + A_4 X^4 + ⋯ + A_0` and `y`:

* `A_i ≡ 0 (mod ℓ₁)` for `i = 2,3,4`, `A_0 = ℓ₁ m` with `m ≡ 1 (mod ℓ₁)`, `A_1 ≡ -r₁ (mod ℓ₁)`,
  `y ≡ 1 (mod ℓ₁)`;
* `A + y r₂ X ≡ q₂ (mod ℓ₂)` (`y ≡ 0`);
* `A + y r₃ X ≡ u X (X - 1) (X - 2) (mod ℓ₃)` (`y ≡ 0`).

`quinticA`, `quinticY` compute these (`crt`); **`quinticData_spec`** shows that they satisfy
`QuinticData h`.

Uncharged local steps: eleven runs of `crt` over three primes (`crtOps_le`), three Fermat inverses,
one product of a quadratic and a cubic.
-/

open Polynomial

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheory

/-- Coefficients of `q₂` modulo `ℓ₂`. -/
def t2c (l₂ : ℕ) (q2 : ℤ[X]) (i : ℕ) : ℤ := q2.coeff i % l₂

/-- `u` reduced: `[u₀ mod ℓ₃, u₁ mod ℓ₃, 1]`. -/
def ulist (l₃ : ℕ) (u : ℤ[X]) : List ℤ := [u.coeff 0 % l₃, u.coeff 1 % l₃, 1]

/-- `X (X - 1) (X - 2) = X^3 - 3X^2 + 2X`. -/
def cubicL : List ℤ := [0, 2, -3, 1]

/-- The coefficient list of `u X (X - 1)(X - 2)`. -/
def t3l (l₃ : ℕ) (u : ℤ[X]) : List ℤ := pmul (ulist l₃ u) cubicL

/-- Coefficients of the target modulo `ℓ₃`. -/
def t3c (l₃ : ℕ) (u : ℤ[X]) (i : ℕ) : ℤ := (t3l l₃ u).getD i 0 % l₃

/-- The coefficient `A_i` for `i = 2, 3, 4`. -/
def aCoef (l₁ l₂ l₃ : ℕ) (q2 u : ℤ[X]) (i : ℕ) : ℤ :=
  (crt [(0, l₁), (t2c l₂ q2 i, l₂), (t3c l₃ u i, l₃)]).1

/-- `m` with `A_0 = ℓ₁ m`. -/
def mCoef (l₁ l₂ l₃ : ℕ) (q2 u : ℤ[X]) : ℤ :=
  (crt [(1, l₁), (t2c l₂ q2 0 * invP l₂ l₁, l₂), (t3c l₃ u 0 * invP l₃ l₁, l₃)]).1

/-- The coefficient `A_1`. -/
def a1Coef (l₁ l₂ l₃ r₁ : ℕ) (q2 u : ℤ[X]) : ℤ :=
  (crt [(-(r₁ : ℤ), l₁), (t2c l₂ q2 1, l₂), (t3c l₃ u 1, l₃)]).1

/-- The coefficient list of `A`. -/
def quinticA (l₁ l₂ l₃ r₁ : ℕ) (q2 u : ℤ[X]) : List ℤ :=
  [l₁ * mCoef l₁ l₂ l₃ q2 u, a1Coef l₁ l₂ l₃ r₁ q2 u, aCoef l₁ l₂ l₃ q2 u 2,
    aCoef l₁ l₂ l₃ q2 u 3, aCoef l₁ l₂ l₃ q2 u 4, 1]

/-- `y ≡ 1 (mod ℓ₁)`, `y ≡ 0 (mod ℓ₂ ℓ₃)`. -/
def quinticY (l₁ l₂ l₃ : ℕ) : ℤ := (crt [(1, l₁), (0, l₂), (0, l₃)]).1

section Spec

variable {l₁ l₂ l₃ : ℕ}

theorem crt3 (hp₁ : l₁.Prime) (hp₂ : l₂.Prime) (hp₃ : l₃.Prime) (h12 : l₁ ≠ l₂) (h13 : l₁ ≠ l₃)
    (h23 : l₂ ≠ l₃) (a b c : ℤ) :
    (crt [(a, l₁), (b, l₂), (c, l₃)]).1 ≡ a [ZMOD l₁] ∧ (crt [(a, l₁), (b, l₂), (c, l₃)]).1 ≡ b [ZMOD l₂] ∧
      (crt [(a, l₁), (b, l₂), (c, l₃)]).1 ≡ c [ZMOD l₃] := by
  have hpr : ∀ rl ∈ [(a, l₁), (b, l₂), (c, l₃)], rl.2.Prime := by
    intro rl hrl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrl
    rcases hrl with rfl | rfl | rfl <;> assumption
  have hnd : ([(a, l₁), (b, l₂), (c, l₃)].map Prod.snd).Nodup := by
    simp [h12, h13, h23]
  obtain ⟨-, -, -, h⟩ := crt_spec _ hpr hnd
  exact ⟨h (a, l₁) (by simp), h (b, l₂) (by simp), h (c, l₃) (by simp)⟩

theorem zmod_eq_of_modEq {n : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD n]) : (a : ZMod n) = b :=
  (ZMod.intCast_eq_intCast_iff _ _ _).2 h

theorem dvd_of_modEq_zero {n : ℕ} {a : ℤ} (h : a ≡ 0 [ZMOD n]) : (n : ℤ) ∣ a := by
  have := Int.ModEq.dvd h.symm; simpa using this

theorem not_dvd_of_modEq_one {n : ℕ} (hn : n.Prime) {a : ℤ} (h : a ≡ 1 [ZMOD n]) : ¬ (n : ℤ) ∣ a := by
  intro hd
  have h1 : (n : ℤ) ∣ 1 := by
    have := dvd_add (Int.ModEq.dvd h) hd
    simpa using this
  have : n ∣ 1 := by exact_mod_cast h1
  exact hn.one_lt.ne' (Nat.dvd_one.1 this)

theorem toPoly_quinticA_coeff (l₁ l₂ l₃ r₁ : ℕ) (q2 u : ℤ[X]) (i : ℕ) :
    (toPoly (quinticA l₁ l₂ l₃ r₁ q2 u)).coeff i = (quinticA l₁ l₂ l₃ r₁ q2 u).getD i 0 :=
  coeff_toPoly _ _

theorem quinticA_monic (l₁ l₂ l₃ r₁ : ℕ) (q2 u : ℤ[X]) :
    (toPoly (quinticA l₁ l₂ l₃ r₁ q2 u)).Monic ∧ (toPoly (quinticA l₁ l₂ l₃ r₁ q2 u)).natDegree = 5 := by
  have hle := natDegree_toPoly_le (quinticA l₁ l₂ l₃ r₁ q2 u)
  have hlen : (quinticA l₁ l₂ l₃ r₁ q2 u).length = 6 := rfl
  have h5 : (toPoly (quinticA l₁ l₂ l₃ r₁ q2 u)).coeff 5 = 1 := by
    rw [coeff_toPoly]; rfl
  have hd : (toPoly (quinticA l₁ l₂ l₃ r₁ q2 u)).natDegree = 5 := by
    refine le_antisymm (by rw [hlen] at hle; exact hle) ?_
    exact le_natDegree_of_ne_zero (by rw [h5]; norm_num)
  exact ⟨by rw [Monic, leadingCoeff, hd, h5], hd⟩

theorem t3l_getD_five (l₃ : ℕ) (u : ℤ[X]) : (t3l l₃ u).getD 5 0 = 1 := by
  simp [t3l, ulist, cubicL, pmul, padd, pscale]

theorem t3l_getD_ge (l₃ : ℕ) (u : ℤ[X]) {i : ℕ} (hi : 6 ≤ i) : (t3l l₃ u).getD i 0 = 0 := by
  apply List.getD_eq_default
  have : (t3l l₃ u).length = 6 := by simp [t3l, ulist, cubicL, pmul, padd, pscale]
  omega

theorem quinticA_getD_ge (l₁ l₂ l₃ r₁ : ℕ) (q2 u : ℤ[X]) {i : ℕ} (hi : 6 ≤ i) :
    (quinticA l₁ l₂ l₃ r₁ q2 u).getD i 0 = 0 := by
  apply List.getD_eq_default; simp [quinticA]; omega

set_option maxHeartbeats 800000 in
/-- **The computed quintic satisfies `QuinticData`.** -/
theorem quinticData_spec {h : ℤ[X]} {l₁ l₂ l₃ r₁ r₂ r₃ : ℕ} (hp₁ : l₁.Prime) (hp₂ : l₂.Prime)
    (hp₃ : l₃.Prime) (h12 : l₁ ≠ l₂) (h13 : l₁ ≠ l₃) (h23 : l₂ ≠ l₃)
    (n₁ : ¬ l₁ ∣ 30 * h.discr.natAbs) (n₂ : ¬ l₂ ∣ 30 * h.discr.natAbs)
    (n₃ : ¬ l₃ ∣ 30 * h.discr.natAbs) (hr₁ : (l₁ : ℤ) ∣ h.eval (r₁ : ℤ))
    (hr₂ : (l₂ : ℤ) ∣ h.eval (r₂ : ℤ)) (hr₃ : (l₃ : ℤ) ∣ h.eval (r₃ : ℤ)) (q2 u : ℤ[X])
    (hq2 : (q2.map (Int.castRingHom (ZMod l₂))).Monic ∧
      Irreducible (q2.map (Int.castRingHom (ZMod l₂))) ∧
      (q2.map (Int.castRingHom (ZMod l₂))).natDegree = 5)
    (hu : (u.map (Int.castRingHom (ZMod l₃))).Monic ∧
      Irreducible (u.map (Int.castRingHom (ZMod l₃))) ∧
      (u.map (Int.castRingHom (ZMod l₃))).natDegree = 2) :
    ∃ Q : QuinticData h, Q.A = toPoly (quinticA l₁ l₂ l₃ r₁ q2 u) ∧ Q.y = quinticY l₁ l₂ l₃ ∧
      Q.l₁ = l₁ ∧ Q.l₂ = l₂ ∧ Q.l₃ = l₃ ∧ Q.r₁ = r₁ ∧ Q.r₂ = r₂ ∧ Q.r₃ = r₃ := by
  classical
  haveI : Fact l₂.Prime := ⟨hp₂⟩
  haveI : Fact l₃.Prime := ⟨hp₃⟩
  set A := toPoly (quinticA l₁ l₂ l₃ r₁ q2 u) with hA
  set y := quinticY l₁ l₂ l₃ with hy
  obtain ⟨hAm, hAd⟩ := quinticA_monic l₁ l₂ l₃ r₁ q2 u
  have hcA : ∀ i, A.coeff i = (quinticA l₁ l₂ l₃ r₁ q2 u).getD i 0 := fun i => coeff_toPoly _ _
  obtain ⟨y1, y2, y3⟩ := crt3 hp₁ hp₂ hp₃ h12 h13 h23 1 0 0
  obtain ⟨m1, m2, m3⟩ := crt3 hp₁ hp₂ hp₃ h12 h13 h23 1 (t2c l₂ q2 0 * invP l₂ l₁)
    (t3c l₃ u 0 * invP l₃ l₁)
  obtain ⟨a1, a2, a3⟩ := crt3 hp₁ hp₂ hp₃ h12 h13 h23 (-(r₁ : ℤ)) (t2c l₂ q2 1) (t3c l₃ u 1)
  have hc : ∀ i, aCoef l₁ l₂ l₃ q2 u i ≡ 0 [ZMOD l₁] ∧ aCoef l₁ l₂ l₃ q2 u i ≡ t2c l₂ q2 i [ZMOD l₂] ∧
      aCoef l₁ l₂ l₃ q2 u i ≡ t3c l₃ u i [ZMOD l₃] := fun i =>
    crt3 hp₁ hp₂ hp₃ h12 h13 h23 0 (t2c l₂ q2 i) (t3c l₃ u i)
  -- the inverses of `ℓ₁`
  have hinv₂ : ((l₁ : ℤ) : ZMod l₂) * (invP l₂ l₁ : ZMod l₂) = 1 := mul_invP (by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    intro hd; exact h12 ((Nat.prime_dvd_prime_iff_eq hp₂ hp₁).1 hd).symm)
  have hinv₃ : ((l₁ : ℤ) : ZMod l₃) * (invP l₃ l₁ : ZMod l₃) = 1 := mul_invP (by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    intro hd; exact h13 ((Nat.prime_dvd_prime_iff_eq hp₃ hp₁).1 hd).symm)
  -- congruences in `ZMod`
  have m2' : ((mCoef l₁ l₂ l₃ q2 u : ℤ) : ZMod l₂) =
      ((t2c l₂ q2 0 * invP l₂ l₁ : ℤ) : ZMod l₂) := zmod_eq_of_modEq m2
  have m3' : ((mCoef l₁ l₂ l₃ q2 u : ℤ) : ZMod l₃) =
      ((t3c l₃ u 0 * invP l₃ l₁ : ℤ) : ZMod l₃) := zmod_eq_of_modEq m3
  have a2' : ((a1Coef l₁ l₂ l₃ r₁ q2 u : ℤ) : ZMod l₂) = ((t2c l₂ q2 1 : ℤ) : ZMod l₂) :=
    zmod_eq_of_modEq a2
  have a3' : ((a1Coef l₁ l₂ l₃ r₁ q2 u : ℤ) : ZMod l₃) = ((t3c l₃ u 1 : ℤ) : ZMod l₃) :=
    zmod_eq_of_modEq a3
  have y2' : ((y : ℤ) : ZMod l₂) = 0 := by
    have := zmod_eq_of_modEq y2; rw [Int.cast_zero] at this; exact this
  have y3' : ((y : ℤ) : ZMod l₃) = 0 := by
    have := zmod_eq_of_modEq y3; rw [Int.cast_zero] at this; exact this
  have c2' : ∀ i, ((aCoef l₁ l₂ l₃ q2 u i : ℤ) : ZMod l₂) = ((t2c l₂ q2 i : ℤ) : ZMod l₂) :=
    fun i => zmod_eq_of_modEq (hc i).2.1
  have c3' : ∀ i, ((aCoef l₁ l₂ l₃ q2 u i : ℤ) : ZMod l₃) = ((t3c l₃ u i : ℤ) : ZMod l₃) :=
    fun i => zmod_eq_of_modEq (hc i).2.2
  have hq : ∀ j, (q2.map (Int.castRingHom (ZMod l₂))).coeff j = ((t2c l₂ q2 j : ℤ) : ZMod l₂) := by
    intro j; rw [coeff_map, t2c, eq_intCast, ZMod.intCast_mod]
  have ht : ∀ j, ((t3c l₃ u j : ℤ) : ZMod l₃) = (((t3l l₃ u).getD j 0 : ℤ) : ZMod l₃) := by
    intro j; rw [t3c, ZMod.intCast_mod]
  have hq5 : (q2.map (Int.castRingHom (ZMod l₂))).coeff 5 = 1 := by
    have := hq2.1.coeff_natDegree; rwa [hq2.2.2] at this
  -- the coefficients of `A + y r X`
  have hcoef : ∀ (R : Type) [CommRing R] (r : ℕ) (i : ℕ),
      ((A + C (y * r) * X).map (Int.castRingHom R)).coeff i =
        ((((quinticA l₁ l₂ l₃ r₁ q2 u).getD i 0 : ℤ) : R) + if i = 1 then ((y : ℤ) : R) * r else 0) := by
    intro R _ r i
    rw [coeff_map, coeff_add, coeff_C_mul_X, hcA, map_add]
    split_ifs <;> simp
  -- modulo `ℓ₂`
  have heq₂ : (A + C (y * r₂) * X).map (Int.castRingHom (ZMod l₂)) =
      q2.map (Int.castRingHom (ZMod l₂)) := by
    ext i
    rw [hcoef]
    match i with
    | 0 =>
      rw [if_neg (by norm_num), add_zero, hq]
      change (((l₁ : ℤ) * mCoef l₁ l₂ l₃ q2 u : ℤ) : ZMod l₂) = _
      rw [Int.cast_mul, m2', Int.cast_mul]
      linear_combination ((t2c l₂ q2 0 : ℤ) : ZMod l₂) * hinv₂
    | 1 =>
      rw [if_pos rfl, y2', zero_mul, add_zero, hq]
      exact a2'
    | 2 => rw [if_neg (by norm_num), add_zero, hq]; exact c2' 2
    | 3 => rw [if_neg (by norm_num), add_zero, hq]; exact c2' 3
    | 4 => rw [if_neg (by norm_num), add_zero, hq]; exact c2' 4
    | 5 =>
      rw [if_neg (by norm_num), add_zero, hq5]
      change (((1 : ℤ)) : ZMod l₂) = 1
      simp
    | i + 6 =>
      rw [quinticA_getD_ge _ _ _ _ _ _ (by omega), if_neg (by omega),
        coeff_eq_zero_of_natDegree_lt (by rw [hq2.2.2]; omega)]
      simp
  -- modulo `ℓ₃`
  have hu' : u.map (Int.castRingHom (ZMod l₃)) =
      (toPoly (ulist l₃ u)).map (Int.castRingHom (ZMod l₃)) := by
    ext i
    rw [coeff_map (p := toPoly _), coeff_toPoly]
    match i with
    | 0 =>
      rw [coeff_map]
      change _ = (((u.coeff 0 % l₃ : ℤ)) : ZMod l₃)
      rw [ZMod.intCast_mod]; rfl
    | 1 =>
      rw [coeff_map]
      change _ = (((u.coeff 1 % l₃ : ℤ)) : ZMod l₃)
      rw [ZMod.intCast_mod]; rfl
    | 2 =>
      have := hu.1.coeff_natDegree
      rw [hu.2.2] at this
      rw [this]
      change (1 : ZMod l₃) = (((1 : ℤ)) : ZMod l₃)
      simp
    | i + 3 =>
      rw [coeff_eq_zero_of_natDegree_lt (by rw [hu.2.2]; omega)]
      have : (ulist l₃ u).getD (i + 3) 0 = 0 := List.getD_eq_default _ _ (by simp [ulist])
      rw [this]; simp
  have hcub : (∏ i : Fin 3, (X - C ((((i : ℕ) : ℤ)) : ZMod l₃))) =
      (toPoly cubicL).map (Int.castRingHom (ZMod l₃)) := by
    rw [Fin.prod_univ_three]
    simp [cubicL, toPoly_cons]
    have h2 : (C (2 : ZMod l₃)) = 2 := map_ofNat C 2
    rw [h2]
    ring
  have heq₃ : (A + C (y * r₃) * X).map (Int.castRingHom (ZMod l₃)) =
      u.map (Int.castRingHom (ZMod l₃)) * ∏ i : Fin 3, (X - C ((((i : ℕ) : ℤ)) : ZMod l₃)) := by
    rw [hu', hcub, ← Polynomial.map_mul, ← toPoly_pmul]
    change _ = (toPoly (t3l l₃ u)).map _
    ext i
    rw [hcoef, coeff_map, coeff_toPoly]
    match i with
    | 0 =>
      rw [if_neg (by norm_num), add_zero, eq_intCast, ← ht]
      change (((l₁ : ℤ) * mCoef l₁ l₂ l₃ q2 u : ℤ) : ZMod l₃) = _
      rw [Int.cast_mul, m3', Int.cast_mul]
      linear_combination ((t3c l₃ u 0 : ℤ) : ZMod l₃) * hinv₃
    | 1 =>
      rw [if_pos rfl, y3', zero_mul, add_zero, eq_intCast, ← ht]
      exact a3'
    | 2 => rw [if_neg (by norm_num), add_zero, eq_intCast, ← ht]; exact c3' 2
    | 3 => rw [if_neg (by norm_num), add_zero, eq_intCast, ← ht]; exact c3' 3
    | 4 => rw [if_neg (by norm_num), add_zero, eq_intCast, ← ht]; exact c3' 4
    | 5 =>
      rw [if_neg (by norm_num), add_zero, t3l_getD_five]
      rfl
    | i + 6 =>
      rw [quinticA_getD_ge _ _ _ _ _ _ (by omega), if_neg (by omega), t3l_getD_ge _ _ (by omega)]
      simp
  -- the conditions at `ℓ₁`
  have e2 : (l₁ : ℤ) ∣ A.coeff 2 := by rw [hcA]; exact dvd_of_modEq_zero (hc 2).1
  have e3 : (l₁ : ℤ) ∣ A.coeff 3 := by rw [hcA]; exact dvd_of_modEq_zero (hc 3).1
  have e4 : (l₁ : ℤ) ∣ A.coeff 4 := by rw [hcA]; exact dvd_of_modEq_zero (hc 4).1
  have e0 : A.coeff 0 = l₁ * mCoef l₁ l₂ l₃ q2 u := by rw [hcA]; rfl
  have em : ¬ (l₁ : ℤ) ∣ mCoef l₁ l₂ l₃ q2 u := not_dvd_of_modEq_one hp₁ m1
  have e1 : (l₁ : ℤ) ∣ A.coeff 1 + y * r₁ := by
    rw [hcA]
    change (l₁ : ℤ) ∣ a1Coef l₁ l₂ l₃ r₁ q2 u + y * r₁
    apply dvd_of_modEq_zero
    have : a1Coef l₁ l₂ l₃ r₁ q2 u + y * r₁ ≡ -(r₁ : ℤ) + 1 * r₁ [ZMOD l₁] :=
      Int.ModEq.add a1 (Int.ModEq.mul_right _ y1)
    simpa using this
  have ey : ¬ (l₁ : ℤ) ∣ y := not_dvd_of_modEq_one hp₁ y1
  exact ⟨QuinticData.mk A y l₁ l₂ l₃ r₁ r₂ r₃ (u.map (Int.castRingHom (ZMod l₃)))
    (mCoef l₁ l₂ l₃ q2 u) hp₁ hp₂ hp₃ h12 h13 h23 n₁ n₂ n₃ hr₁ hr₂ hr₃ hAm hAd e2 e3 e4 e0 em e1 ey
    (by rw [heq₂]; exact hq2.2.1) hu.1 hu.2.1 hu.2.2 heq₃, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end Spec

end GaloisGroups.E2E.NumberTheoryProg
