import GaloisGroups.PrimeDegree
import GaloisGroups.E2E.Towers.LiBound

/-!
# Theorem C2 (3): a certificate prime below `(δ^{-1} p log |disc f|)^{C/δ}`

Let `G ≤ Sym(ℤ/p)` be the transitive Galois group of `f` (degree `p` prime), `D = |disc f|`, and
`Frob q ∈ G` a Frobenius element at each prime `q ∤ D` (up to conjugacy; only fixed-point counts
enter). For `k = 2, 3` the `k`-point algebra of `f` is a product of number fields `M_j`, one for
each `G`-orbit on injective `k`-tuples, of degree `≤ p^3` (`KPointCount`).

Inputs, all explicit:

* `KPointCount.sum_approx` (algebraic input, Dedekind): for `q ∤ D`, `π_k(Frob_q)` is the number
  of degree-one primes above `q` in the `k`-point algebra; the primes of `M_j` of degree `≥ 2` and
  norm `≤ x` number at most `deg_j √x`, and those above primes dividing `D` at most
  `deg_j log₂ D ≤ 2 deg_j log D`.
* `FSWComponents` [FSW26, Thm 1.1 (a)] with `L = K = M_j` and `C = {1}`:
  `|π_{M_j}(x) - Li x| ≤ c₁ x^{1-δ} log(Δ_{M_j}^{1/δ} x^{n_{M_j}})`.
* `DiscComponents` [Ser81, Prop. 6] with `Δ_M^{[L:M]} ≤ Δ_L`: `log Δ_{M_j} ≤ p^{c_d} log D`.

Group theory from the repository: `sum_phi_fixCount`, `one_le_moment_of_not_isSolvable`,
`phi_eq_descFactorial`, `phi_nonneg_and_pos_iff`.

`certC2_exists`: if `G` is not solvable, there is a prime `q ∤ D`,
`q ≤ (δ^{-1} p log D)^{C/δ}`, at which `Frob_q` fixes between `2` and `p - 1` roots; `C` depends
only on `c₁` and `c_d`.
-/

namespace GaloisGroups

open MulAction Real

variable {p : ℕ} [hp : Fact p.Prime]

/-- `∑_{q ≤ x, q prime, q ∤ D} F q`. -/
noncomputable def primeSum (D : ℕ) (x : ℝ) (F : ℕ → ℝ) : ℝ :=
  ∑ q ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun q => q.Prime ∧ ¬ q ∣ D), F q

open scoped Classical in
/-- The component fields of the `k`-point algebra of `f`, through their degrees `deg j`, log
discriminants `logDisc j` and prime counting functions `count j x = π_{M_j}(x)`. -/
structure KPointCount (G : Subgroup (Equiv.Perm (ZMod p))) (Frob : ℕ → Equiv.Perm (ZMod p))
    (D : ℕ) (k : ℕ) where
  /-- the components, one for each `G`-orbit on injective `k`-tuples -/
  J : Type
  [fin : Fintype J]
  card_J : Fintype.card J = Fintype.card (Quotient (orbitRel G (Fin k ↪ ZMod p)))
  /-- `[M_j : ℚ]` -/
  deg : J → ℕ
  deg_le : ∀ j, deg j ≤ p ^ 3
  /-- `log Δ_{M_j}` -/
  logDisc : J → ℝ
  /-- `π_{M_j}(x)`, the number of primes of `M_j` of norm at most `x` -/
  count : J → ℝ → ℝ
  /-- the algebraic input: `∑_{q ≤ x, q ∤ D} π_k(Frob_q)` counts the degree-one primes of the
  components, up to the primes of higher degree and those above the divisors of `D` -/
  sum_approx : ∀ x : ℝ, 2 < x →
    |primeSum D x (fun q => ((fixCount (Frob q)).descFactorial k : ℝ)) - ∑ j, count j x| ≤
      ∑ j, (deg j : ℝ) * (√x + 2 * Real.log D)

attribute [instance] KPointCount.fin

/-- **Effective Chebotarev** [FSW26, Thm 1.1 (a)] (C. Frei, E. Sofos, M. Widmer, arXiv:2610.18491),
applied to each component `M` with `L = K = M`, `C = {1}`, `𝒢 = 1`: for `x > 2`,
`|π_M(x) - Li x| ≤ c₁ x^{1-δ} log(Δ_M^{1/δ} x^{n_M})`, where `ζ_M` has no zeros in
`Re s > 1 - δ` (under QRH). -/
def FSWComponents {G : Subgroup (Equiv.Perm (ZMod p))} {Frob : ℕ → Equiv.Perm (ZMod p)} {D k : ℕ}
    (T : KPointCount G Frob D k) (δ c₁ : ℝ) : Prop :=
  ∀ j x, 2 < x → |T.count j x - Li x| ≤ c₁ * x ^ (1 - δ) * (T.logDisc j / δ + T.deg j * Real.log x)

/-- **Discriminant bound** [Ser81, Prop. 6] (J.-P. Serre, *Quelques applications du théorème de
densité de Chebotarev*, Publ. Math. IHÉS 54 (1981)), with `Δ_M^{[L:M]} ≤ Δ_L` for the Galois
closure `L` inside the splitting field: `0 ≤ log Δ_{M_j} ≤ p^{c_d} log |disc f|`. -/
def DiscComponents {G : Subgroup (Equiv.Perm (ZMod p))} {Frob : ℕ → Equiv.Perm (ZMod p)} {D k : ℕ}
    (T : KPointCount G Frob D k) (cd : ℕ) : Prop :=
  ∀ j, 0 ≤ T.logDisc j ∧ T.logDisc j ≤ (p : ℝ) ^ cd * Real.log D

section Estimate

variable {G : Subgroup (Equiv.Perm (ZMod p))} {Frob : ℕ → Equiv.Perm (ZMod p)} {D k : ℕ}

open scoped Classical in
theorem card_J_le (T : KPointCount G Frob D k) (hk : k ≤ 3) : Fintype.card T.J ≤ p ^ 3 := by
  rw [T.card_J]
  calc Fintype.card (Quotient (orbitRel G (Fin k ↪ ZMod p)))
      ≤ Fintype.card (Fin k ↪ ZMod p) := Fintype.card_quotient_le _
    _ = p.descFactorial k := by rw [Fintype.card_embedding_eq, Fintype.card_fin, ZMod.card]
    _ ≤ p ^ k := Nat.descFactorial_le_pow p k
    _ ≤ p ^ 3 := Nat.pow_le_pow_right hp.out.pos hk

open scoped Classical in
/-- **The prime sum of `π_k(Frob_q)`**: `|S_k(x) - o_k Li x| ≤ (c₁ + 2) p^{c_d + 6} B(x)` with
`B(x) = x^{1-δ} (δ^{-1} log D + log x)`, for `x ≥ 3`. -/
theorem primeSum_approx (T : KPointCount G Frob D k) (hk : k ≤ 3) {δ c₁ : ℝ} {cd : ℕ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hc₁ : 1 ≤ c₁) (hD : 2 ≤ D)
    (hcheb : FSWComponents T δ c₁) (hdisc : DiscComponents T cd) {x : ℝ} (hx : 3 ≤ x) :
    |primeSum D x (fun q => ((fixCount (Frob q)).descFactorial k : ℝ)) -
        Fintype.card (Quotient (orbitRel G (Fin k ↪ ZMod p))) * Li x| ≤
      (c₁ + 2) * (p : ℝ) ^ (cd + 6) * (x ^ (1 - δ) * (Real.log D / δ + Real.log x)) := by
  set L := Real.log D with hL
  set B := x ^ (1 - δ) * (L / δ + Real.log x) with hB
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have hL0 : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < D by omega))
  have hx0 : 0 < x := by linarith
  have hlogx : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hxpow : 1 ≤ x ^ (1 - δ) := Real.one_le_rpow (by linarith) (by linarith)
  have hsqrt : √x ≤ x ^ (1 - δ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hℓ : 0 ≤ L / δ := div_nonneg hL0.le hδ0.le
  have hB1 : x ^ (1 - δ) ≤ B := by
    rw [hB]
    nlinarith
  have hLB : 2 * L ≤ B := by
    have : 2 * L ≤ L / δ := by
      rw [le_div_iff₀ hδ0]
      nlinarith
    rw [hB]
    nlinarith
  have hpk : ∀ e ≤ cd + 3, (p : ℝ) ^ e ≤ (p : ℝ) ^ (cd + 3) := fun e he =>
    pow_le_pow_right₀ hp1 he
  -- each component contributes at most `(c₁ + 2) p^{c_d+3} B`
  have hterm : ∀ j, c₁ * x ^ (1 - δ) * (T.logDisc j / δ + T.deg j * Real.log x) +
      (T.deg j : ℝ) * (√x + 2 * L) ≤ (c₁ + 2) * (p : ℝ) ^ (cd + 3) * B := by
    intro j
    obtain ⟨hd0, hd⟩ := hdisc j
    have hdeg : (T.deg j : ℝ) ≤ (p : ℝ) ^ 3 := by exact_mod_cast T.deg_le j
    have hdeg' : (T.deg j : ℝ) ≤ (p : ℝ) ^ (cd + 3) := hdeg.trans (hpk 3 (by omega))
    have hcd : (p : ℝ) ^ cd ≤ (p : ℝ) ^ (cd + 3) := hpk cd (by omega)
    have h1 : T.logDisc j / δ ≤ (p : ℝ) ^ (cd + 3) * (L / δ) := by
      rw [mul_div_assoc']
      apply div_le_div_of_nonneg_right _ hδ0.le
      nlinarith
    have h2 : T.logDisc j / δ + T.deg j * Real.log x ≤ (p : ℝ) ^ (cd + 3) * (L / δ + Real.log x) := by
      nlinarith
    have hP0 : (0 : ℝ) ≤ (p : ℝ) ^ (cd + 3) := by positivity
    have hxp0 : 0 ≤ x ^ (1 - δ) := by positivity
    have h3 : c₁ * x ^ (1 - δ) * (T.logDisc j / δ + T.deg j * Real.log x) ≤
        c₁ * (p : ℝ) ^ (cd + 3) * B := by
      rw [hB]
      have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by linarith : (0:ℝ) ≤ c₁) hxp0)
      nlinarith
    have h4 : (T.deg j : ℝ) * (√x + 2 * L) ≤ 2 * (p : ℝ) ^ (cd + 3) * B := by
      have hs : √x + 2 * L ≤ 2 * B := by linarith
      have hdeg0 : (0 : ℝ) ≤ T.deg j := Nat.cast_nonneg _
      nlinarith
    nlinarith
  -- sum over the components
  have hcardJ : (Fintype.card T.J : ℝ) ≤ (p : ℝ) ^ 3 := by exact_mod_cast card_J_le T hk
  have hsumLi : ∑ j : T.J, Li x = Fintype.card (Quotient (orbitRel G (Fin k ↪ ZMod p))) * Li x := by
    rw [Finset.sum_const, Finset.card_univ, T.card_J, nsmul_eq_mul]
  have happrox := T.sum_approx x (by linarith)
  have hcheb' : |∑ j, T.count j x - ∑ j : T.J, Li x| ≤
      ∑ j, c₁ * x ^ (1 - δ) * (T.logDisc j / δ + T.deg j * Real.log x) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hcheb j x (by linarith))
  have htot : |primeSum D x (fun q => ((fixCount (Frob q)).descFactorial k : ℝ)) -
      ∑ j : T.J, Li x| ≤ ∑ j : T.J, (c₁ + 2) * (p : ℝ) ^ (cd + 3) * B := by
    calc _ ≤ |primeSum D x (fun q => ((fixCount (Frob q)).descFactorial k : ℝ)) - ∑ j, T.count j x|
          + |∑ j, T.count j x - ∑ j : T.J, Li x| := abs_sub_le _ _ _
      _ ≤ (∑ j, (T.deg j : ℝ) * (√x + 2 * L)) +
          ∑ j, c₁ * x ^ (1 - δ) * (T.logDisc j / δ + T.deg j * Real.log x) := add_le_add happrox hcheb'
      _ = ∑ j, (c₁ * x ^ (1 - δ) * (T.logDisc j / δ + T.deg j * Real.log x) +
          (T.deg j : ℝ) * (√x + 2 * L)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => add_comm _ _
      _ ≤ _ := Finset.sum_le_sum fun j _ => hterm j
  rw [hsumLi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htot
  have hB0 : 0 ≤ B := by linarith
  calc _ ≤ (Fintype.card T.J : ℝ) * ((c₁ + 2) * (p : ℝ) ^ (cd + 3) * B) := htot
    _ ≤ (p : ℝ) ^ 3 * ((c₁ + 2) * (p : ℝ) ^ (cd + 3) * B) :=
        mul_le_mul_of_nonneg_right hcardJ (by positivity)
    _ = (c₁ + 2) * (p : ℝ) ^ (cd + 6) * B := by ring

end Estimate

open scoped Classical in
/-- **Theorem C2 (3)** (plan item G.31, `certC2_exists`). Let `G ≤ Sym(ℤ/p)` be transitive and
not solvable, with Frobenius elements `Frob q ∈ G`, `D = |disc f| ≥ 2`, `0 < δ ≤ 1/2`, and assume
the effective Chebotarev theorem [FSW26] and the discriminant bound [Ser81] for the components of
the `2`- and `3`-point algebras. Then some prime `q ∤ D` with
`q ≤ (δ^{-1} p log D)^{C/δ}` is a certificate: `Frob_q` fixes between `2` and `p - 1` roots.
Here `C = K + 4 + 8 (⌈8 (c₁ + 2)⌉ + K + 4)` with `K = c_d + 7`. -/
theorem certC2_exists (G : Subgroup (Equiv.Perm (ZMod p)))
    (htrans : ∀ x y : ZMod p, ∃ g ∈ G, g x = y) (hns : ¬ Group.IsSolvable G)
    (Frob : ℕ → Equiv.Perm (ZMod p)) (D : ℕ) (hD : 2 ≤ D) {δ c₁ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) (hc₁ : 1 ≤ c₁) (cd : ℕ)
    (T2 : KPointCount G Frob D 2) (T3 : KPointCount G Frob D 3)
    (hcheb2 : FSWComponents T2 δ c₁) (hcheb3 : FSWComponents T3 δ c₁)
    (hdisc2 : DiscComponents T2 cd) (hdisc3 : DiscComponents T3 cd) :
    ∃ q, q.Prime ∧ ¬ q ∣ D ∧
      (q : ℝ) ≤ ((p : ℝ) * Real.log D / δ) ^
        (((cd + 7 + 4 + 8 * (⌈4 * (2 * (c₁ + 2))⌉₊ + (cd + 7) + 4) : ℕ) : ℝ) / δ) ∧
      2 ≤ fixCount (Frob q) ∧ fixCount (Frob q) ≤ p - 1 := by
  set L := Real.log D with hL
  set y : ℝ := (p : ℝ) * L / δ with hy
  set a : ℝ := 2 * (c₁ + 2) with ha
  set K : ℕ := cd + 7 with hK
  set X : ℝ := y ^ (((K + 4 + 8 * (⌈4 * a⌉₊ + K + 4) : ℕ) : ℝ) / δ) with hX
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hL0 : (1 / 2 : ℝ) < L := by
    have h2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact h2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hD))
  have hδinv : 2 ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hy2 : 2 ≤ y := by
    rw [hy, mul_div_assoc]
    have : 1 ≤ L / δ := by rw [le_div_iff₀ hδ0]; linarith
    nlinarith
  have hδy : 1 / δ ≤ y := by
    rw [hy, mul_div_assoc, div_eq_mul_one_div L δ]
    have : 1 ≤ (p : ℝ) * L := by nlinarith
    nlinarith
  have hℓy : L / δ ≤ y := by
    rw [hy, mul_div_assoc]
    have : 0 ≤ L / δ := div_nonneg (by linarith) hδ0.le
    nlinarith
  have hdom := li_dominates (a := a) K hy2 hδ0 hδ hδy hℓy (by linarith)
  rw [← hX] at hdom
  -- `X ≥ 3`
  have hX3 : 3 ≤ X := by
    have hCδ : (2 : ℝ) ≤ (((K + 4 + 8 * (⌈4 * a⌉₊ + K + 4) : ℕ) : ℝ) / δ) := by
      rw [le_div_iff₀ hδ0]
      have : (1 : ℝ) ≤ ((K + 4 + 8 * (⌈4 * a⌉₊ + K + 4) : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ K + 4 + 8 * (⌈4 * a⌉₊ + K + 4) by omega)
      linarith
    have h1 := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ y) hCδ
    have h2 : (4 : ℝ) ≤ y ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
    rw [← hX] at h1
    linarith
  -- the moment sum
  set φ : ℕ → ℝ := fun q => ((fixCount (Frob q) : ℝ) * (fixCount (Frob q) - 1) *
    (p - fixCount (Frob q))) with hφ
  set S2 := primeSum D X (fun q => ((fixCount (Frob q)).descFactorial 2 : ℝ))
  set S3 := primeSum D X (fun q => ((fixCount (Frob q)).descFactorial 3 : ℝ))
  have hφsum : primeSum D X φ = (p - 2) * S2 - S3 := by
    simp only [primeSum, S2, S3, hφ, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    have := phi_eq_descFactorial (fixCount (Frob q)) p
    exact_mod_cast this
  set o2 := Fintype.card (Quotient (orbitRel G (Fin 2 ↪ ZMod p)))
  set o3 := Fintype.card (Quotient (orbitRel G (Fin 3 ↪ ZMod p)))
  have hm₀ : (1 : ℝ) ≤ (p - 2) * o2 - o3 := by
    have := one_le_moment_of_not_isSolvable G htrans hns
    exact_mod_cast this
  set B := X ^ (1 - δ) * (L / δ + Real.log X) with hB
  have hE2 := primeSum_approx T2 (by norm_num) hδ0 hδ hc₁ hD hcheb2 hdisc2 hX3
  have hE3 := primeSum_approx T3 (by norm_num) hδ0 hδ hc₁ hD hcheb3 hdisc3 hX3
  rw [← hL, ← hB] at hE2 hE3
  have hLi0 : 0 ≤ Li X := by
    have := Li_ge (by linarith : (2 : ℝ) ≤ X)
    have hlog : 0 < Real.log X := Real.log_pos (by linarith)
    have : 0 ≤ (X - 2) / Real.log X := div_nonneg (by linarith) hlog.le
    linarith
  set E := (c₁ + 2) * (p : ℝ) ^ (cd + 6) * B with hE
  have hB0 : 0 ≤ B := by
    rw [hB]
    have : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    have : 0 ≤ L / δ := div_nonneg (by linarith) hδ0.le
    positivity
  have hpos : 0 < primeSum D X φ := by
    rw [hφsum]
    have h2 := (abs_le.mp hE2).1
    have h3 := (abs_le.mp hE3).2
    have hp2' : (0 : ℝ) ≤ p - 2 := by linarith
    have hA : (p - 2) * (o2 * Li X - E) ≤ (p - 2) * S2 :=
      mul_le_mul_of_nonneg_left (by linarith) hp2'
    have hA' : (p - 2) * (o2 * Li X - E) = ((p - 2) * o2) * Li X - (p - 2) * E := by ring
    have hm : Li X ≤ ((p - 2) * o2 - o3) * Li X := le_mul_of_one_le_left hLi0 hm₀
    have hm' : ((p - 2) * o2 - o3) * Li X = ((p - 2) * o2) * Li X - o3 * Li X := by ring
    have hE0 : 0 ≤ E := by
      rw [hE]
      exact mul_nonneg (mul_nonneg (by linarith) (by positivity)) hB0
    have hpy : (p : ℝ) ≤ y := by
      rw [hy, mul_div_assoc]
      have : 1 ≤ L / δ := by rw [le_div_iff₀ hδ0]; linarith
      nlinarith
    have hpK : (p : ℝ) ^ K ≤ y ^ K := pow_le_pow_left₀ (by linarith) hpy K
    have hpE : (p : ℝ) * E = (c₁ + 2) * (p : ℝ) ^ K * B := by rw [hE, hK]; ring
    have hPB : 0 ≤ (p : ℝ) ^ K * B := mul_nonneg (by positivity) hB0
    have haB : (c₁ + 2) * (p : ℝ) ^ K * B ≤ a * y ^ K * B :=
      calc (c₁ + 2) * (p : ℝ) ^ K * B = (c₁ + 2) * ((p : ℝ) ^ K * B) := by ring
        _ ≤ a * ((p : ℝ) ^ K * B) := mul_le_mul_of_nonneg_right (by rw [ha]; linarith) hPB
        _ ≤ a * (y ^ K * B) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpK hB0) (by rw [ha]; linarith)
        _ = a * y ^ K * B := by ring
    have hsplit : (p - 2) * E + E = (p : ℝ) * E - E := by ring
    have hdom' : a * y ^ K * B < Li X := hdom
    linarith  -- a positive term gives a certificate
  by_contra hcon
  have hle : primeSum D X φ ≤ 0 := by
    refine Finset.sum_nonpos fun q hq => ?_
    rw [Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨hqX, hqp, hqD⟩ := hq
    by_contra hqpos
    push Not at hqpos
    apply hcon
    have hqposZ : (0 : ℤ) < (fixCount (Frob q) : ℤ) * ((fixCount (Frob q) : ℤ) - 1) *
        ((p : ℤ) - fixCount (Frob q)) := by
      simp only [hφ] at hqpos
      exact_mod_cast hqpos
    have hcert := ((phi_nonneg_and_pos_iff (fixCount (Frob q) : ℤ) p (Nat.cast_nonneg _)
      (by exact_mod_cast fixCount_le _)).2).mp hqposZ
    refine ⟨q, hqp, hqD, ?_, by exact_mod_cast hcert.1, ?_⟩
    · calc (q : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hqX
        _ ≤ X := Nat.floor_le (by linarith)
    · have h := hcert.2
      have hp1 := hp.out.one_lt
      omega
  linarith
end GaloisGroups
