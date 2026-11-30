import GaloisGroups.E2E.NumberTheoryProg.P12Prog
import GaloisGroups.E2E.CameronGalois.SLPCost

/-!
# Proposition 1.2: sizes of the intermediate data of `red12`

* `crt_bound`: for positive moduli, `0 ≤ crt rs < ∏ ℓ`;
* `quinticA_natAbs_le`, `quinticY_natAbs_le`: for moduli `1 ≤ ℓ_j ≤ B`, the coefficients of `A` are
  at most `B^4` and `|y| ≤ B^3`;
* `natAbs_normPoly_le`, `polySize_N_le`: the coefficients of the norm polynomial are at most
  `2^{2s + (k+1)(4B+3)}`, and `size N ≤ (8k+9)(2s + (k+1)(4B+3) + 2) + 2`;
* `approxSize_coordPt_le`: the matched point has size at most `2((s+2) + 2((s+1)k² + 3) + 4)`;
* `meas_phiE_le`, `cMax_le`: the expression `Φ_c` has measure `≤ phiB k d (bitLen c)`, and
  `cMax k ≤ 2^{7k+1}`.
-/

open Polynomial

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ### CRT -/

theorem crt_fold_bound : ∀ (rs : List (ℤ × ℕ)) (x M : ℤ), 0 < M → 0 ≤ x → x < M →
    (∀ rl ∈ rs, 1 ≤ rl.2) →
    (rs.foldl crtStep (x, M)).2 = M * ((rs.map fun rl => (rl.2 : ℤ)).prod) ∧
      0 ≤ (rs.foldl crtStep (x, M)).1 ∧ (rs.foldl crtStep (x, M)).1 < (rs.foldl crtStep (x, M)).2
  | [], x, M, hM, hx, hxM, _ => by simp [hx, hxM]
  | (r, l) :: rs, x, M, hM, hx, hxM, hpos => by
    have hl : (1 : ℤ) ≤ l := by exact_mod_cast hpos (r, l) (by simp)
    set t : ℤ := ((r - x) * invP l M) % (l : ℤ) with ht
    have ht0 : 0 ≤ t := Int.emod_nonneg _ (by omega)
    have ht1 : t < l := Int.emod_lt_of_pos _ (by omega)
    have hstep : crtStep (x, M) (r, l) = (x + M * t, M * l) := rfl
    have hx0 : 0 ≤ x + M * t := by have := mul_nonneg hM.le ht0; omega
    have hx1 : x + M * t < M * l := by nlinarith
    obtain ⟨h1, h2, h3⟩ := crt_fold_bound rs (x + M * t) (M * l) (by positivity) hx0 hx1
      (fun rl hrl => hpos rl (List.mem_cons_of_mem _ hrl))
    have hfold : ((r, l) :: rs).foldl crtStep (x, M) = rs.foldl crtStep (crtStep (x, M) (r, l)) :=
      rfl
    rw [hfold, hstep]
    refine ⟨?_, h2, h3⟩
    rw [h1]; simp only [List.map_cons, List.prod_cons]; ring

/-- For positive moduli, `0 ≤ crt rs < ∏ ℓ`. -/
theorem crt_bound (rs : List (ℤ × ℕ)) (hpos : ∀ rl ∈ rs, 1 ≤ rl.2) :
    0 ≤ (crt rs).1 ∧ (crt rs).1 < (rs.map fun rl => (rl.2 : ℤ)).prod := by
  obtain ⟨h1, h2, h3⟩ := crt_fold_bound rs 0 1 one_pos le_rfl one_pos hpos
  rw [crt]
  refine ⟨h2, ?_⟩
  rw [h1, one_mul] at h3; exact h3

theorem crt3_natAbs_le {B l₁ l₂ l₃ : ℕ} (h1 : 1 ≤ l₁) (h2 : 1 ≤ l₂) (h3 : 1 ≤ l₃) (b1 : l₁ ≤ B)
    (b2 : l₂ ≤ B) (b3 : l₃ ≤ B) (r₁ r₂ r₃ : ℤ) :
    (crt [(r₁, l₁), (r₂, l₂), (r₃, l₃)]).1.natAbs ≤ B ^ 3 := by
  obtain ⟨h0, hlt⟩ := crt_bound [(r₁, l₁), (r₂, l₂), (r₃, l₃)] (by
    intro rl hrl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrl
    rcases hrl with rfl | rfl | rfl <;> assumption)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hlt
  have hB : ((l₁ : ℤ) * (l₂ * l₃)) ≤ (B : ℤ) ^ 3 := by
    have e1 : (l₁ : ℤ) ≤ B := by exact_mod_cast b1
    have e2 : (l₂ : ℤ) ≤ B := by exact_mod_cast b2
    have e3 : (l₃ : ℤ) ≤ B := by exact_mod_cast b3
    have p1 : (0 : ℤ) ≤ l₁ := by positivity
    have p2 : (0 : ℤ) ≤ l₂ := by positivity
    have p3 : (0 : ℤ) ≤ l₃ := by positivity
    calc (l₁ : ℤ) * (l₂ * l₃) ≤ B * (B * B) := by gcongr
      _ = (B : ℤ) ^ 3 := by ring
  have : ((crt [(r₁, l₁), (r₂, l₂), (r₃, l₃)]).1.natAbs : ℤ) ≤ (B : ℤ) ^ 3 := by
    rw [Int.natAbs_of_nonneg h0]; omega
  exact_mod_cast this

/-! ### The quintic -/

theorem quinticA_natAbs_le {B l₁ l₂ l₃ : ℕ} (h1 : 1 ≤ l₁) (h2 : 1 ≤ l₂) (h3 : 1 ≤ l₃)
    (b1 : l₁ ≤ B) (b2 : l₂ ≤ B) (b3 : l₃ ≤ B) (r₁ : ℕ) (q2 u : ℤ[X]) :
    ∀ z ∈ quinticA l₁ l₂ l₃ r₁ q2 u, z.natAbs ≤ B ^ 4 := by
  have hB1 : 1 ≤ B := le_trans h1 b1
  have hc := fun r₁ r₂ r₃ => crt3_natAbs_le h1 h2 h3 b1 b2 b3 r₁ r₂ r₃
  have hB34 : B ^ 3 ≤ B ^ 4 := Nat.pow_le_pow_right hB1 (by norm_num)
  intro z hz
  simp only [quinticA, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    have := hc 1 (t2c l₂ q2 0 * invP l₂ l₁) (t3c l₃ u 0 * invP l₃ l₁)
    calc l₁ * (mCoef l₁ l₂ l₃ q2 u).natAbs ≤ B * B ^ 3 := Nat.mul_le_mul b1 this
      _ = B ^ 4 := by ring
  · exact (hc _ _ _).trans hB34
  · exact (hc _ _ _).trans hB34
  · exact (hc _ _ _).trans hB34
  · exact (hc _ _ _).trans hB34
  · simp only [Int.natAbs_one]; exact Nat.one_le_pow _ _ hB1

theorem quinticY_natAbs_le {B l₁ l₂ l₃ : ℕ} (h1 : 1 ≤ l₁) (h2 : 1 ≤ l₂) (h3 : 1 ≤ l₃)
    (b1 : l₁ ≤ B) (b2 : l₂ ≤ B) (b3 : l₃ ≤ B) : (quinticY l₁ l₂ l₃).natAbs ≤ B ^ 3 :=
  crt3_natAbs_le h1 h2 h3 b1 b2 b3 _ _ _

theorem l1_le_of_natAbs_le {l : List ℤ} {M : ℕ} (h : ∀ z ∈ l, z.natAbs ≤ M) :
    l1 l ≤ l.length * M := by
  unfold l1
  have := List.sum_le_card_nsmul (l.map Int.natAbs) M (fun x hx => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx; exact h z hz)
  rwa [List.length_map, smul_eq_mul] at this

theorem length_quinticA (l₁ l₂ l₃ r₁ : ℕ) (q2 u : ℤ[X]) :
    (quinticA l₁ l₂ l₃ r₁ q2 u).length = 6 := rfl

/-! ### The norm polynomial -/

theorem natDegree_lt_polySize (f : ℤ[X]) : f.natDegree < polySize f := by
  unfold polySize
  have : ∑ _i ∈ Finset.range (f.natDegree + 1), 1 ≤
      ∑ i ∈ Finset.range (f.natDegree + 1), bitLen (f.coeff i) :=
    Finset.sum_le_sum fun i _ => by unfold bitLen; omega
  simp at this; omega

theorem natAbs_coeff_le_two_pow (f : ℤ[X]) (i : ℕ) : (f.coeff i).natAbs ≤ 2 ^ polySize f := by
  by_cases hi : i ≤ f.natDegree
  · have h1 := bitLen_coeff_le_polySize f i hi
    have h2 : (f.coeff i).natAbs < 2 ^ Nat.size (f.coeff i).natAbs := Nat.lt_size_self _
    have h3 : 2 ^ Nat.size (f.coeff i).natAbs ≤ 2 ^ polySize f :=
      Nat.pow_le_pow_right (by norm_num) (by unfold bitLen at h1; omega)
    omega
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp

theorem l1_coeffs_le (f : ℤ[X]) : l1 (coeffs f) ≤ 2 ^ (2 * polySize f) := by
  have h1 := l1_le_of_natAbs_le (l := coeffs f) (M := 2 ^ polySize f) (fun z hz => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz; exact natAbs_coeff_le_two_pow f i)
  rw [length_coeffs] at h1
  have h2 := natDegree_lt_polySize f
  have h3 : polySize f < 2 ^ polySize f := Nat.lt_two_pow_self
  calc l1 (coeffs f) ≤ (f.natDegree + 1) * 2 ^ polySize f := h1
    _ ≤ 2 ^ polySize f * 2 ^ polySize f := Nat.mul_le_mul_right _ (by omega)
    _ = 2 ^ (2 * polySize f) := by rw [← pow_add]; ring_nf

theorem l1_two (y : ℤ) : l1 [0, y] = y.natAbs := by simp [l1]

theorem pow_four_le_two_pow (B : ℕ) : B ^ 4 ≤ 2 ^ (4 * B) := by
  have : B ≤ 2 ^ B := Nat.lt_two_pow_self.le
  calc B ^ 4 ≤ (2 ^ B) ^ 4 := Nat.pow_le_pow_left this 4
    _ = 2 ^ (4 * B) := by rw [← pow_mul, mul_comm]

/-- The exponent bounding the coefficients of `N`. -/
def expN (s k B : ℕ) : ℕ := 2 * s + (k + 1) * (4 * B + 3)

theorem natAbs_normPoly_le (f : ℤ[X]) {Al : List ℤ} {y : ℤ} {B : ℕ} (hB : 1 ≤ B)
    (hAl : ∀ z ∈ Al, z.natAbs ≤ B ^ 4) (hAlen : Al.length = 6) (hy : y.natAbs ≤ B ^ 3) :
    ∀ z ∈ normPoly (coeffs f) Al y, z.natAbs ≤ 2 ^ expN (polySize f) f.natDegree B := by
  intro z hz
  have h1 := natAbs_le_l1 hz
  rw [normPoly, l1_pscale] at h1
  have hsgn : ((-1 : ℤ) ^ ((coeffs f).length - 1)).natAbs = 1 := by
    rw [Int.natAbs_pow]; simp
  rw [hsgn, one_mul] at h1
  have h2 := l1_homog_le (pneg Al) [0, y] (coeffs f)
  rw [l1_pneg, l1_two, length_coeffs] at h2
  have hA := l1_le_of_natAbs_le hAl
  rw [hAlen] at hA
  have hB34 : B ^ 3 ≤ B ^ 4 := Nat.pow_le_pow_right hB (by norm_num)
  have hbase : l1 Al + y.natAbs + 1 ≤ 2 ^ (4 * B + 3) := by
    have := pow_four_le_two_pow B
    have h8 : 8 * B ^ 4 ≤ 2 ^ (4 * B + 3) := by rw [pow_add]; omega
    have : 1 ≤ B ^ 4 := Nat.one_le_pow _ _ hB
    omega
  calc z.natAbs ≤ l1 (coeffs f) * (l1 Al + y.natAbs + 1) ^ (f.natDegree + 1) := h1.trans h2
    _ ≤ 2 ^ (2 * polySize f) * (2 ^ (4 * B + 3)) ^ (f.natDegree + 1) :=
        Nat.mul_le_mul (l1_coeffs_le f) (Nat.pow_le_pow_left hbase _)
    _ = 2 ^ expN (polySize f) f.natDegree B := by
        rw [← pow_mul, ← pow_add, expN]; ring_nf

theorem length_normPoly_le (f : ℤ[X]) {Al : List ℤ} (hAlen : Al.length = 6) (y : ℤ) :
    (normPoly (coeffs f) Al y).length ≤ 8 * f.natDegree + 9 := by
  have := length_homog_le (pneg Al) [0, y] (coeffs f)
  rw [length_pneg, hAlen, length_coeffs] at this
  simp only [normPoly, length_pscale, List.length_cons, List.length_nil] at this ⊢
  omega

theorem polySize_intPoly_le_of {l : List ℤ} {E : ℕ} (h : ∀ z ∈ l, z.natAbs ≤ 2 ^ E) :
    polySize (intPoly l) ≤ l.length * (E + 2) + 2 := by
  refine (polySize_intPoly_le l).trans ?_
  have := List.sum_le_card_nsmul (l.map bitLen) (E + 2) (fun x hx => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx; exact bitLen_le_of_natAbs_le (h z hz))
  rw [List.length_map, smul_eq_mul] at this
  omega

/-- **Size of the norm polynomial.** -/
theorem polySize_N_le (f : ℤ[X]) {Al : List ℤ} {y : ℤ} {B : ℕ} (hB : 1 ≤ B)
    (hAl : ∀ z ∈ Al, z.natAbs ≤ B ^ 4) (hAlen : Al.length = 6) (hy : y.natAbs ≤ B ^ 3) :
    polySize (intPoly (normPoly (coeffs f) Al y)) ≤
      (8 * f.natDegree + 9) * (expN (polySize f) f.natDegree B + 2) + 2 := by
  have h1 := polySize_intPoly_le_of (natAbs_normPoly_le f hB hAl hAlen hy)
  have h2 := length_normPoly_le f hAlen y
  have h3 := Nat.mul_le_mul_right (expN (polySize f) f.natDegree B + 2) h2
  omega

/-! ### The matched point -/

theorem abs_clampC_le (T : ℕ) (z : ℚ × ℚ) :
    |(clampC T z).1| ≤ 2 ^ T ∧ |(clampC T z).2| ≤ 2 ^ T := by
  unfold clampC
  split_ifs with h
  · exact h
  · simp only [abs_zero]; exact ⟨by positivity, by positivity⟩

theorem ratSize_roundGrid_le (p T : ℕ) {q : ℚ} (hq : |q| ≤ 2 ^ T) :
    ratSize (roundGrid p q) ≤ (T + 1) + 2 * p + 4 := by
  apply ratSize_le_of_dyadic
  · exact ⟨round (q * 2 ^ p), rfl⟩
  · have h1 := abs_roundGrid_sub p q
    have h2 : (1 / 2 / 2 ^ p : ℚ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℚ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
      linarith
    have h3 : (1 : ℚ) ≤ 2 ^ T := one_le_pow₀ (by norm_num)
    calc |roundGrid p q| ≤ |roundGrid p q - q| + |q| := by
          have := abs_sub_abs_le_abs_sub (roundGrid p q) q; linarith
      _ ≤ 1 + 2 ^ T := by linarith
      _ ≤ 2 ^ (T + 1) := by rw [pow_succ]; linarith

/-- **Size of the matched point.** -/
theorem approxSize_coordPt_le (h : ℤ[X]) (Al : List ℤ) (y : ℤ) (x : ℚ × ℚ) :
    approxSize (coordPt h Al y x) ≤
      2 * ((polySize h + 2) + 2 * ((polySize h + 1) * h.natDegree ^ 2 + 3) + 4) := by
  unfold coordPt approxSize roundC
  obtain ⟨h1, h2⟩ := abs_clampC_le (polySize h + 1) (gammaQ Al y x)
  have e1 := ratSize_roundGrid_le ((polySize h + 1) * h.natDegree ^ 2 + 3) _ h1
  have e2 := ratSize_roundGrid_le ((polySize h + 1) * h.natDegree ^ 2 + 3) _ h2
  simp only
  omega

/-! ### The expressions `Φ_c` -/

/-- The measure bound of `Φ_c` with `k` blocks, `d` powers and constant of bit length `b`. -/
def phiB (k d b : ℕ) : ℕ := k * (d * (d * (b + 8) + 11) + 6) + 4

theorem meas_phiE_le {M k : ℕ} (v : Fin k → Fin M) (d c : ℕ) :
    (phiE v d c).meas ≤ phiB k d (bitLen (c : ℤ)) := by
  unfold phiE phiB
  set b := bitLen (c : ℤ) with hb
  have hterm : ∀ (i : Fin k) (j : ℕ), j < d →
      (SExpr.mul (SExpr.powE (SExpr.const (c : ℤ)) (j + 1))
        (SExpr.powE (SExpr.var (v i)) (j + 1))).meas ≤ d * (b + 8) + 9 := by
    intro i j hj
    have h1 := SExpr.meas_mul_le (SExpr.powE (SExpr.const (c : ℤ)) (j + 1))
      (SExpr.powE (SExpr.var (v i)) (j + 1))
    have h2 := SExpr.meas_powE_le (SExpr.const (c : ℤ) : SExpr M) (j + 1)
    have h3 := SExpr.meas_powE_le (SExpr.var (v i)) (j + 1)
    rw [SExpr.meas_const, ← hb] at h2
    rw [SExpr.meas_var] at h3
    have h6 : (j + 1) * (b + 8) ≤ d * (b + 8) := Nat.mul_le_mul_right _ (by omega)
    linarith
  have hinner : ∀ i : Fin k, (SExpr.sumE ((List.range d).map fun j =>
      SExpr.mul (SExpr.powE (SExpr.const (c : ℤ)) (j + 1))
        (SExpr.powE (SExpr.var (v i)) (j + 1)))).meas ≤ d * (d * (b + 8) + 11) + 4 := by
    intro i
    have := SExpr.meas_sumE_le _ (d * (b + 8) + 9) (fun e he => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
      exact hterm i j (List.mem_range.1 hj))
    rw [List.length_map, List.length_range] at this
    linarith
  have := SExpr.meas_sumE_le ((List.finRange k).map fun i => SExpr.sumE ((List.range d).map
      fun j => SExpr.mul (SExpr.powE (SExpr.const (c : ℤ)) (j + 1))
        (SExpr.powE (SExpr.var (v i)) (j + 1)))) (d * (d * (b + 8) + 11) + 4) (fun e he => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
    exact hinner i)
  rw [List.length_map, List.length_finRange] at this
  linarith

theorem phiB_mono {k d b k' d' b' : ℕ} (hk : k ≤ k') (hd : d ≤ d') (hb : b ≤ b') :
    phiB k d b ≤ phiB k' d' b' := by
  unfold phiB
  gcongr

theorem choose_two_le (m : ℕ) : m.choose 2 ≤ m ^ 2 := by
  rw [Nat.choose_two_right]
  calc m * (m - 1) / 2 ≤ m * (m - 1) := Nat.div_le_self _ _
    _ ≤ m * m := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = m ^ 2 := (sq m).symm

theorem cMax_le (k : ℕ) : cMax k ≤ 2 ^ (7 * k + 1) := by
  unfold cMax
  have h1 : (5 ^ k).choose 2 ≤ 2 ^ (5 * k) := by
    calc (5 ^ k).choose 2 ≤ (5 ^ k) ^ 2 := choose_two_le _
      _ = 25 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ 32 ^ k := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (5 * k) := by rw [pow_mul]; norm_num
  have h2 : 2 * k ≤ 2 ^ (2 * k) := by
    have := (Nat.lt_two_pow_self (n := 2 * k)).le
    exact this
  have h3 : 2 * k * (5 ^ k).choose 2 ≤ 2 ^ (2 * k) * 2 ^ (5 * k) := Nat.mul_le_mul h2 h1
  have h4 : 2 ^ (2 * k) * 2 ^ (5 * k) = 2 ^ (7 * k) := by rw [← pow_add]; ring_nf
  have h5 : 1 ≤ 2 ^ (7 * k) := Nat.one_le_two_pow
  rw [pow_succ]; omega

theorem bitLen_le_of_le_cMax {k c : ℕ} (hc : c ≤ cMax k) : bitLen (c : ℤ) ≤ 7 * k + 3 := by
  have := bitLen_le_of_natAbs_le (z := (c : ℤ)) (m := 7 * k + 1)
    (by rw [Int.natAbs_natCast]; exact hc.trans (cMax_le k))
  omega

/-- The measure of the program `phiSLP` for `c ≤ cMax k`, `d = 2k`. -/
theorem slpMeasure_phiSLP_le {M k : ℕ} (hM : 0 < M) (grp : Fin k → List ℕ) {c : ℕ}
    (hc : c ≤ cMax k) (m : Fin (5 ^ k)) :
    slpMeasure (phiSLP hM grp (2 * k) c m) ≤ phiB k (2 * k) (7 * k + 3) := by
  unfold phiSLP
  exact (SExpr.slpMeasure_toSLP_le _).trans
    ((meas_phiE_le _ _ _).trans (phiB_mono le_rfl le_rfl (bitLen_le_of_le_cMax hc)))

end GaloisGroups.E2E.NumberTheoryProg
