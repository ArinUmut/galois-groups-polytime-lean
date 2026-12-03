import Mathlib
import GaloisGroups.E2E.Primitive.LiteratureExt
import GaloisGroups.E2E.Classical.Orders
import GaloisGroups.E2E.Classical.OuterQuotient
import GaloisGroups.E2E.Classical.Transvections
import GaloisGroups.E2E.Classical.Transitivity
import GaloisGroups.ProjectiveGeometry

/-!
# Constructive Lean proofs of `AschbacherClassical1984` (`ClassicalCert`)

Proves `fha_prime_of_aschbacher`, `psl_cert_of_aschbacher`, `psp_cert_of_aschbacher`,
`psu_cert_of_aschbacher`, `pomega_cert_of_aschbacher`, and `aschbacherClassical_proved` from
`PrimitiveLiterature` (`Aschbacher1984`, `Liebeck1985ClassS`, `PraegerSaxl1980`,
`KohlOutBound`, `WittGeneral`, `ClassicalPolarGeneration`).
-/

noncomputable section

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction GaloisGroups GaloisGroups.E2E

open scoped LinearAlgebra.Projectivization commutatorElement TensorProduct

/-! ### Arithmetic bounds for `C₆`, `C₇`, and `S` -/

section ArithBounds

theorem nat_le_two_pow_pred {r : ℕ} (hr : 2 ≤ r) : r ≤ 2 ^ (r - 1) := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    have h2 : 2 ≤ 2 ^ (r - 1) := by
      have : 2 ≤ r := hr
      exact this.trans ih
    rw [show r + 1 - 1 = (r - 1) + 1 by omega, pow_succ]
    omega

theorem four_sq_add_two_mul_le {k : ℕ} (hk : 2 ≤ k) : 4 * k ^ 2 + 2 * k ≤ 6 * 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h8k : 8 * k + 6 ≤ 6 * 2 ^ k := by
      clear ih
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ihk =>
        rw [pow_succ]
        omega
    rw [pow_succ 2 k]
    have hstep : 4 * (k + 1) ^ 2 + 2 * (k + 1) = (4 * k ^ 2 + 2 * k) + (8 * k + 6) := by ring
    rw [hstep]
    omega

theorem pred_mul_two_pow_le_pow {r k : ℕ} (hr : 3 ≤ r) (hk : 2 ≤ k) :
    (r - 1) * 2 ^ k ≤ r ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hsub : (r - 1) * 4 ≤ r ^ 2 := by
      zify [show 1 ≤ r by omega]
      nlinarith
    simpa using hsub
  | succ k hk ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, mul_comm ((r - 1) * 2 ^ k) 2]
    calc 2 * ((r - 1) * 2 ^ k) ≤ r * ((r - 1) * 2 ^ k) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ r * r ^ k := Nat.mul_le_mul_left _ ih
      _ = r ^ k * r := mul_comm _ _

/-- Uniform `C₆` order exponent bound: `r^{4k^2 + 2k} ≤ 2^{6 r^k}` for `r ≥ 2, k ≥ 1, r^k ≥ 3`. -/
theorem c6_pow_bound {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (_h3 : 3 ≤ r ^ k) :
    r ^ (4 * k ^ 2 + 2 * k) ≤ 2 ^ (6 * r ^ k) := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · have h6 : 4 * 1 ^ 2 + 2 * 1 = 6 := by norm_num
    rw [h6, pow_one, mul_comm 6 r, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 6
  · have h42 : 4 * k ^ 2 + 2 * k ≤ 6 * 2 ^ k := four_sq_add_two_mul_le hk2
    rcases Nat.eq_or_lt_of_le hr with rfl | hr3
    · exact Nat.pow_le_pow_right (by norm_num) h42
    · have hbase : r ^ (4 * k ^ 2 + 2 * k) ≤ r ^ (6 * 2 ^ k) :=
        Nat.pow_le_pow_right (by omega) h42
      have h1 : r ≤ 2 ^ (r - 1) := nat_le_two_pow_pred hr
      have h2 : (r - 1) * (6 * 2 ^ k) ≤ 6 * r ^ k := by
        have := pred_mul_two_pow_le_pow hr3 hk2
        nlinarith
      calc r ^ (4 * k ^ 2 + 2 * k)
          ≤ r ^ (6 * 2 ^ k) := hbase
        _ ≤ (2 ^ (r - 1)) ^ (6 * 2 ^ k) := Nat.pow_le_pow_left h1 _
        _ = 2 ^ ((r - 1) * (6 * 2 ^ k)) := by rw [← pow_mul]
        _ ≤ 2 ^ (6 * r ^ k) := Nat.pow_le_pow_right (by norm_num) h2

theorem add_one_le_two_pow_two_pow (t : ℕ) : t + 1 ≤ 2 ^ 2 ^ t := by
  have h1 : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
  have h2 : 2 ^ t ≤ 2 ^ 2 ^ t := Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le
  exact h1.trans h2

/-- `t! ≤ 2^{2^t}` for all `t`. -/
theorem factorial_le_two_pow_two_pow (t : ℕ) : t.factorial ≤ 2 ^ 2 ^ t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [Nat.factorial_succ, pow_succ 2 t, mul_two, pow_add]
    exact Nat.mul_le_mul (add_one_le_two_pow_two_pow t) ih

/-- `t * a₀^2 ≤ 2 * a₀^t` for `a₀ ≥ 2, t ≥ 2`. -/
theorem c7_dim_bound {a₀ t : ℕ} (ha : 2 ≤ a₀) (ht : 2 ≤ t) : t * a₀ ^ 2 ≤ 2 * a₀ ^ t := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    have ha2 : a₀ ^ 2 ≤ a₀ ^ t := Nat.pow_le_pow_right (by omega) ht
    have hmul : 3 * a₀ ^ t ≤ 2 * (a₀ ^ t * a₀) := by nlinarith
    have hstep : (t + 1) * a₀ ^ 2 = t * a₀ ^ 2 + a₀ ^ 2 := by ring
    rw [hstep, pow_succ a₀ t]
    nlinarith

/-- `(d + 2)(d + 1) < 2^d - 1` for `d ≥ 9`. -/
theorem mul_add_two_lt_two_pow_sub_one {d : ℕ} (hd : 9 ≤ d) :
    (d + 2) * (d + 1) < 2 ^ d - 1 := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have hd2 : 512 ≤ 2 ^ d := by
      calc 512 = 2 ^ 9 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    have hstep : (d + 1 + 2) * (d + 1 + 1) ≤ 2 * ((d + 2) * (d + 1)) := by nlinarith
    rw [pow_succ]
    omega

/-- `(d + 2)! < 2^{8(d - 2)}` for `9 ≤ d ≤ 24`. -/
theorem factorial_add_two_lt_pow {d : ℕ} (hd1 : 9 ≤ d) (hd2 : d ≤ 24) :
    (d + 2).factorial < 2 ^ (8 * (d - 2)) := by
  induction d, hd1 using Nat.le_induction with
  | base => norm_num
  | succ d hd1 ih =>
    have ih' := ih (by omega)
    rw [show d + 1 + 2 = (d + 2) + 1 by omega, Nat.factorial_succ,
      show 8 * (d + 1 - 2) = 8 + 8 * (d - 2) by omega, pow_add]
    have h28 : d + 3 ≤ 2 ^ 8 := by omega
    calc (d + 2 + 1) * (d + 2).factorial
        ≤ 2 ^ 8 * (d + 2).factorial := Nat.mul_le_mul_right _ h28
      _ < 2 ^ 8 * 2 ^ (8 * (d - 2)) := Nat.mul_lt_mul_of_pos_left ih' (by positivity)

/-- `(d + 2)^4 < 2^{d - 2}` for `d ≥ 25`. -/
theorem pow_four_lt_two_pow_sub_two {d : ℕ} (hd : 25 ≤ d) :
    (d + 2) ^ 4 < 2 ^ (d - 2) := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    rw [show d + 1 - 2 = (d - 2) + 1 by omega, pow_succ]
    have hstep : (d + 3) ^ 4 ≤ 2 * (d + 2) ^ 4 := by
      have h16 : 16 * (d + 3) ≤ 19 * (d + 2) := by omega
      have hpow : 16 ^ 4 * (d + 3) ^ 4 ≤ 19 ^ 4 * (d + 2) ^ 4 := by
        calc 16 ^ 4 * (d + 3) ^ 4 = (16 * (d + 3)) ^ 4 := by ring
          _ ≤ (19 * (d + 2)) ^ 4 := Nat.pow_le_pow_left h16 4
          _ = 19 ^ 4 * (d + 2) ^ 4 := by ring
      have hnum : 19 ^ 4 ≤ 2 * 16 ^ 4 := by norm_num
      have h3 : 16 ^ 4 * (d + 3) ^ 4 ≤ 16 ^ 4 * (2 * (d + 2) ^ 4) := by
        calc 16 ^ 4 * (d + 3) ^ 4 ≤ 19 ^ 4 * (d + 2) ^ 4 := hpow
          _ ≤ (2 * 16 ^ 4) * (d + 2) ^ 4 := Nat.mul_le_mul_right _ hnum
          _ = 16 ^ 4 * (2 * (d + 2) ^ 4) := by ring
      exact Nat.le_of_mul_le_mul_left h3 (by positivity)
    calc (d + 1 + 2) ^ 4 = (d + 3) ^ 4 := by ring_nf
      _ ≤ 2 * (d + 2) ^ 4 := hstep
      _ < 2 * 2 ^ (d - 2) := Nat.mul_lt_mul_of_pos_left ih (by positivity)
      _ = 2 ^ (d - 2) * 2 := mul_comm _ _

/-- `(d + 2)^6 < 3^{d - 2}` for `d ≥ 25`. -/
theorem pow_six_lt_three_pow_sub_two {d : ℕ} (hd : 25 ≤ d) :
    (d + 2) ^ 6 < 3 ^ (d - 2) := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    rw [show d + 1 - 2 = (d - 2) + 1 by omega, pow_succ]
    have hstep : (d + 3) ^ 6 ≤ 3 * (d + 2) ^ 6 := by
      have h28 : 27 * (d + 3) ≤ 28 * (d + 2) := by omega
      have hpow : 27 ^ 6 * (d + 3) ^ 6 ≤ 28 ^ 6 * (d + 2) ^ 6 := by
        calc 27 ^ 6 * (d + 3) ^ 6 = (27 * (d + 3)) ^ 6 := by ring
          _ ≤ (28 * (d + 2)) ^ 6 := Nat.pow_le_pow_left h28 6
          _ = 28 ^ 6 * (d + 2) ^ 6 := by ring
      have hnum : 28 ^ 6 ≤ 3 * 27 ^ 6 := by norm_num
      have h3 : 27 ^ 6 * (d + 3) ^ 6 ≤ 27 ^ 6 * (3 * (d + 2) ^ 6) := by
        calc 27 ^ 6 * (d + 3) ^ 6 ≤ 28 ^ 6 * (d + 2) ^ 6 := hpow
          _ ≤ (3 * 27 ^ 6) * (d + 2) ^ 6 := Nat.mul_le_mul_right _ hnum
          _ = 27 ^ 6 * (3 * (d + 2) ^ 6) := by ring
      exact Nat.le_of_mul_le_mul_left h3 (by positivity)
    calc (d + 1 + 2) ^ 6 = (d + 3) ^ 6 := by ring_nf
      _ ≤ 3 * (d + 2) ^ 6 := hstep
      _ < 3 * 3 ^ (d - 2) := Nat.mul_lt_mul_of_pos_left ih (by positivity)
      _ = 3 ^ (d - 2) * 3 := mul_comm _ _

end ArithBounds

/-! ### Chevalley–Warning and singular/isotropic vector existence -/

section ChevalleySingular

/-- Any quadratic form on a vector space of dimension `≥ 3` over a finite field has a nonzero
singular vector (`FiniteField.char_dvd_card_solutions`). -/
theorem exists_ne_zero_quadratic_eq_zero {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (Q : QuadraticForm K V) (h3 : 3 ≤ Module.finrank K V) :
    ∃ v : V, v ≠ 0 ∧ Q v = 0 := by
  classical
  obtain ⟨p, hp⟩ := CharP.exists K
  have hp0 : p ≠ 0 := CharP.char_ne_zero_of_finite K p
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right hp0
  have : Finite K := inferInstance
  let b := Module.Basis.ofVectorSpace K V
  have : Fintype (Module.Basis.ofVectorSpaceIndex K V) := Fintype.ofFinite _
  let n := Fintype.card (Module.Basis.ofVectorSpaceIndex K V)
  have hn : 3 ≤ n := by
    change 3 ≤ Fintype.card (Module.Basis.ofVectorSpaceIndex K V)
    rwa [← Module.finrank_eq_card_basis b]
  let eι := Fintype.equivFin (Module.Basis.ofVectorSpaceIndex K V)
  let e : (Fin n → K) ≃ₗ[K] V :=
    (LinearEquiv.funCongrLeft K K eι).trans b.equivFun.symm
  let Q' : QuadraticForm K (Fin n → K) := Q.comp e.toLinearMap
  let poly : MvPolynomial (Fin n) K :=
    ∑ i : Fin n,
      (MvPolynomial.C (Q' (Pi.single i 1)) * (MvPolynomial.X i) ^ 2 +
        ∑ j : Fin n, if i < j then
          MvPolynomial.C (QuadraticMap.polarBilin Q' (Pi.single i 1) (Pi.single j 1)) *
            MvPolynomial.X i * MvPolynomial.X j else 0)
  have heval : ∀ x : Fin n → K, MvPolynomial.eval x poly = Q' x := by
    intro x
    have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : K) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    have hq : ∀ s : Finset (Fin n),
        Q' (∑ i ∈ s, x i • Pi.single i (1 : K)) =
          ∑ i ∈ s, (Q' (Pi.single i 1) * x i ^ 2 +
            ∑ j ∈ s, if i < j then
              QuadraticMap.polarBilin Q' (Pi.single i 1) (Pi.single j 1) * x i * x j else 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, QuadraticMap.map_add Q', ih]
        have hpol : QuadraticMap.polar (⇑Q') (x a • Pi.single a (1 : K))
            (∑ i ∈ s, x i • Pi.single i (1 : K)) =
            ∑ i ∈ s, QuadraticMap.polarBilin Q' (Pi.single a 1) (Pi.single i 1) * x a * x i := by
          rw [← QuadraticMap.polarBilin_apply_apply, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
          ring
        rw [hpol, QuadraticMap.map_smul, smul_eq_mul]
        rw [Finset.sum_insert ha]
        have hsum_a : ∑ j ∈ insert a s, (if a < j then
            QuadraticMap.polarBilin Q' (Pi.single a 1) (Pi.single j 1) * x a * x j else 0) =
            ∑ j ∈ s, (if a < j then
              QuadraticMap.polarBilin Q' (Pi.single a 1) (Pi.single j 1) * x a * x j else 0) := by
          rw [Finset.sum_insert ha, ite_eq_right (lt_irrefl a), zero_add]
        have hsum_s : (∑ i ∈ s, ∑ j ∈ insert a s, (if i < j then
            QuadraticMap.polarBilin Q' (Pi.single i 1) (Pi.single j 1) * x i * x j else 0)) =
            (∑ i ∈ s, if i < a then QuadraticMap.polarBilin Q' (Pi.single i 1) (Pi.single a 1) * x i * x a else 0) +
            ∑ i ∈ s, ∑ j ∈ s, (if i < j then
              QuadraticMap.polarBilin Q' (Pi.single i 1) (Pi.single j 1) * x i * x j else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_insert ha]
        conv_rhs => rw [Finset.sum_add_distrib, hsum_a, hsum_s]
        conv_lhs => rw [Finset.sum_add_distrib]
        have hsplit : ∑ i ∈ s, (if i < a then
            QuadraticMap.polarBilin Q' (Pi.single i 1) (Pi.single a 1) * x i * x a else 0) +
            ∑ j ∈ s, (if a < j then
              QuadraticMap.polarBilin Q' (Pi.single a 1) (Pi.single j 1) * x a * x j else 0) =
            ∑ i ∈ s, QuadraticMap.polarBilin Q' (Pi.single a 1) (Pi.single i 1) * x a * x i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ a := fun h => ha (h ▸ hi)
          rcases lt_trichotomy i a with hlt | heq | hgt
          · rw [ite_eq_left hlt, ite_eq_right (not_lt.2 hlt.le), add_zero,
              QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply,
              QuadraticMap.polar_comm]
            ring
          · exact absurd heq hne
          · rw [ite_eq_right (not_lt.2 hgt.le), ite_eq_left hgt, zero_add]
        have hsq : Q' (Pi.single a 1) * x a ^ 2 = (x a * x a) * Q' (Pi.single a 1) := by ring
        rw [← hsplit, ← hsq]
        ring
    conv_rhs => rw [hx]
    rw [hq Finset.univ]
    simp only [poly, map_sum, map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [mul_assoc]
  have hdeg : poly.totalDegree ≤ 2 := by
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X_pow]
    · refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
      split_ifs
      · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        have h1 : (MvPolynomial.C (QuadraticMap.polarBilin Q' (Pi.single i 1) (Pi.single j 1)) *
            MvPolynomial.X i).totalDegree ≤ 1 := by
          refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]
        have h2 : (MvPolynomial.X j : MvPolynomial (Fin n) K).totalDegree ≤ 1 := by
          rw [MvPolynomial.totalDegree_X]
        omega
      · simp
  have hlt : poly.totalDegree < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    omega
  have hdvd := char_dvd_card_solutions p hlt
  have h0_mem : (0 : Fin n → K) ∈ {x : Fin n → K | MvPolynomial.eval x poly = 0} := by
    change MvPolynomial.eval 0 poly = 0
    rw [heval]
    simp [Q']
  have hpos : 0 < Fintype.card {x : Fin n → K | MvPolynomial.eval x poly = 0} :=
    Fintype.card_pos_iff.2 ⟨⟨0, h0_mem⟩⟩
  have hgep : p ≤ Fintype.card {x : Fin n → K | MvPolynomial.eval x poly = 0} :=
    Nat.le_of_dvd hpos hdvd
  have h1lt : 1 < Fintype.card {x : Fin n → K | MvPolynomial.eval x poly = 0} :=
    lt_of_lt_of_le hp_prime.one_lt hgep
  obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card h1lt ⟨0, h0_mem⟩
  refine ⟨e x.1, fun h0 => hx (Subtype.ext (e.injective (h0.trans (map_zero e).symm))), ?_⟩
  have hx0 : MvPolynomial.eval x.1 poly = 0 := x.2
  rw [heval] at hx0
  exact hx0

/-- For a finite field `K` with involution `σ ≠ id`, `x ↦ x * σ x` is surjective onto the fixed
subfield `K^σ`, and `x ↦ x + σ x` is surjective onto `K^σ`. -/
theorem hermitian_norm_trace_surjective {K : Type*} [Field K] [Fintype K]
    (σ : K ≃+* K) (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl K) :
    (∀ a : K, σ a = a → ∃ x : K, x * σ x = a) ∧
    (∀ a : K, σ a = a → ∃ x : K, x + σ x = a) := by
  classical
  have hσσ : ∀ x : K, σ (σ x) = x := fun x => by
    conv_lhs => left; rw [← hσ]
    exact σ.symm_apply_apply x
  let K₀ : Subfield K :=
    { carrier := {a | σ a = a}
      mul_mem' := by rintro a b ha hb; change σ (a * b) = a * b; rw [map_mul, ha, hb]
      one_mem' := map_one σ
      add_mem' := by rintro a b ha hb; change σ (a + b) = a + b; rw [map_add, ha, hb]
      zero_mem' := map_zero σ
      neg_mem' := by rintro a ha; change σ (-a) = -a; rw [map_neg, ha]
      inv_mem' := by rintro a ha; change σ a⁻¹ = a⁻¹; rw [map_inv₀, ha] }
  let σA : K ≃ₐ[K₀] K :=
    { toRingEquiv := σ
      commutes' := fun a => a.2 }
  have hfix : IntermediateField.fixedField (Subgroup.zpowers σA) = ⊥ := by
    rw [eq_bot_iff]
    rintro x hx
    have hσx : σ x = x := hx ⟨σA, Subgroup.mem_zpowers σA⟩
    exact IntermediateField.mem_bot.2 ⟨⟨x, hσx⟩, rfl⟩
  have hord : orderOf σA = 2 := by
    have h2 : σA ^ 2 = 1 := by
      ext x
      change σA (σA x) = x
      exact hσσ x
    have h1 : σA ≠ 1 := fun h => hne (RingEquiv.ext fun x => congrArg (fun f : K ≃ₐ[K₀] K => f x) h)
    have hdvd := orderOf_dvd_of_pow_eq_one h2
    rcases Nat.dvd_prime (by norm_num) |>.1 hdvd with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) h1
    · exact h
  have hdim : Module.finrank K₀ K = 2 := by
    have h1 := IntermediateField.finrank_fixedField_eq_card (Subgroup.zpowers σA)
    rw [hfix, Nat.card_zpowers, hord] at h1
    rw [← Module.finrank_mul_finrank K₀ (⊥ : IntermediateField K₀ K) K,
      IntermediateField.finrank_bot, one_mul, h1]
  constructor
  · intro a ha
    have : Finite K₀ := Subtype.finite
    have : FiniteDimensional K₀ K := FiniteDimensional.of_finrank_pos (by rw [hdim]; omega)
    have htop_fix : IntermediateField.fixedField (⊤ : Subgroup (K ≃ₐ[K₀] K)) = ⊥ :=
      le_bot_iff.1 (le_trans (IntermediateField.fixedField_antitone le_top) hfix.le)
    have : IsGalois K₀ K := IsGalois.of_fixedField_eq_bot K₀ K htop_fix
    obtain ⟨x, hx⟩ := FiniteField.norm_surjective (K := K₀) (K' := K) ⟨a, ha⟩
    refine ⟨x, ?_⟩
    have hnorm := Algebra.norm_eq_prod_automorphisms K₀ x
    have hne1 : (1 : K ≃ₐ[K₀] K) ≠ σA := fun h =>
      hne (RingEquiv.ext fun y => (congrArg (fun f : K ≃ₐ[K₀] K => f y) h).symm)
    have hsub : ({1, σA} : Finset (K ≃ₐ[K₀] K)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_pair hne1, Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, hdim]
    have hx' : (algebraMap K₀ K (Algebra.norm K₀ x)) = a := by rw [hx]; rfl
    rw [hnorm, ← hsub, Finset.prod_pair hne1] at hx'
    simpa [σA] using hx'
  · intro a ha
    let tr : K →ₗ[K₀] K₀ :=
      { toFun := fun x => ⟨x + σ x, by
          change σ (x + σ x) = x + σ x
          rw [map_add, hσσ, add_comm]⟩
        map_add' := fun x y => Subtype.ext (by simp [map_add]; ring)
        map_smul' := fun c x => Subtype.ext (by
          change (c : K) * x + σ ((c : K) * x) = (c : K) * (x + σ x)
          rw [map_mul, c.2]
          ring) }
    have htr_ne : tr ≠ 0 := by
      intro h0
      have hall : ∀ x : K, x + σ x = 0 := fun x => congrArg Subtype.val (LinearMap.congr_fun h0 x)
      by_cases h2 : (2 : K) = 0
      · obtain ⟨x, hx⟩ : ∃ x : K, σ x ≠ x := by
          by_contra h
          push Not at h
          exact hne (RingEquiv.ext h)
        have hsum := hall x
        have hneg : σ x = -x := eq_neg_of_add_eq_zero_right hsum
        have hneg_eq : -x = x := by
          rw [neg_eq_iff_add_eq_zero, ← two_mul, h2, zero_mul]
        exact hx (hneg.trans hneg_eq)
      · have h1 := hall 1
        rw [map_one, one_add_one_eq_two] at h1
        exact h2 h1
    obtain ⟨w, hw⟩ : ∃ w : K, tr w ≠ 0 := by
      by_contra h
      push Not at h
      exact htr_ne (LinearMap.ext h)
    let a₀ : K₀ := ⟨a, ha⟩
    refine ⟨((a₀ / tr w : K₀) : K) * w, ?_⟩
    have hsm : tr (((a₀ / tr w : K₀) : K) * w) = a₀ := by
      change tr ((a₀ / tr w) • w) = a₀
      rw [tr.map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]
    exact congrArg Subtype.val hsm

theorem hermitian_self_fixed {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {σ : K ≃+* K} {B : V → V → K} (hB : IsHermitianForm σ B) (v : V) :
    σ (B v v) = B v v :=
  (hB.2.2.1 v v).symm

theorem hermitian_add_left {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {σ : K ≃+* K} {B : V → V → K} (hB : IsHermitianForm σ B) (x y z : V) :
    B (x + y) z = B x z + B y z := by
  rw [hB.2.2.1, hB.1, map_add, ← hB.2.2.1, ← hB.2.2.1]

theorem hermitian_smul_left {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {σ : K ≃+* K} {B : V → V → K} (hB : IsHermitianForm σ B) (c : K) (x y : V) :
    B (c • x) y = σ c * B x y := by
  rw [hB.2.2.1, hB.2.1, map_mul, ← hB.2.2.1]

theorem hermitian_sub_right {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {σ : K ≃+* K} {B : V → V → K} (hB : IsHermitianForm σ B) (x y z : V) :
    B x (y - z) = B x y - B x z := by
  rw [sub_eq_add_neg, hB.1, ← neg_one_smul K z, hB.2.1, neg_one_mul, ← sub_eq_add_neg]

theorem hermitian_sub_left {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {σ : K ≃+* K} {B : V → V → K} (hB : IsHermitianForm σ B) (x y z : V) :
    B (x - y) z = B x z - B y z := by
  rw [sub_eq_add_neg, hermitian_add_left hB, ← neg_one_smul K y, hermitian_smul_left hB,
    map_neg, map_one, neg_one_mul, ← sub_eq_add_neg]

theorem hermitian_zero_right {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {σ : K ≃+* K} {B : V → V → K} (hB : IsHermitianForm σ B) (x : V) : B x 0 = 0 := by
  rw [← zero_smul K x, hB.2.1, zero_mul]

/-- Every nondegenerate Hermitian form on a space of dimension `≥ 2` over a finite field has a
nonzero isotropic vector. -/
theorem exists_ne_zero_hermitian_eq_zero {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    {σ : K ≃+* K} (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl K)
    {B : V → V → K} (hB : IsHermitianForm σ B) (h2 : 2 ≤ Module.finrank K V) :
    ∃ v : V, v ≠ 0 ∧ B v v = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace K V
  have : Fintype (Module.Basis.ofVectorSpaceIndex K V) := Fintype.ofFinite _
  have hcard : 2 ≤ Fintype.card (Module.Basis.ofVectorSpaceIndex K V) := by
    rwa [← Module.finrank_eq_card_basis b]
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff (α := Module.Basis.ofVectorSpaceIndex K V).1
    (by omega)
  let u : V := b i
  let v : V := b j
  have hu0 : u ≠ 0 := b.ne_zero i
  by_cases hu : B u u = 0
  · exact ⟨u, hu0, hu⟩
  · let w : V := v - (B u v / B u u) • u
    have hw0 : w ≠ 0 := by
      intro h0
      have hv_eq : v = (B u v / B u u) • u := sub_eq_zero.1 h0
      have hr := congrArg (fun x => b.repr x j) hv_eq
      simp [v, u, hij] at hr
    have huw : B u w = 0 := by
      simp only [w, hermitian_sub_right hB, hB.2.1, div_mul_cancel₀ _ hu, sub_self]
    by_cases hw : B w w = 0
    · exact ⟨w, hw0, hw⟩
    · have hnorm_fix : σ (-(B u u / B w w)) = -(B u u / B w w) := by
        rw [map_neg, map_div₀, hermitian_self_fixed hB u, hermitian_self_fixed hB w]
      obtain ⟨c, hc⟩ := (hermitian_norm_trace_surjective σ hσ hne).1 _ hnorm_fix
      refine ⟨u + c • w, fun h0 => ?_, ?_⟩
      · have hbu : B u (u + c • w) = 0 := by rw [h0, hermitian_zero_right hB u]
        rw [hB.1, hB.2.1, huw, mul_zero, add_zero] at hbu
        exact hu hbu
      · have hwu : B w u = 0 := by rw [hB.2.2.1, huw, map_zero]
        rw [hB.1, hermitian_add_left hB, hermitian_add_left hB, hB.2.1,
          hermitian_smul_left hB, hermitian_smul_left hB, hB.2.1, huw, hwu,
          mul_zero, mul_zero, add_zero, zero_add]
        have hmul : σ c * (c * B w w) = (c * σ c) * B w w := by ring
        rw [hmul, hc]
        have : -(B u u / B w w) * B w w = -B u u := by field_simp [hw]
        rw [this, add_neg_cancel]

/-- Existence of a hyperbolic pair `(e, f)` for a nondegenerate Hermitian form in `dim ≥ 2`. -/
theorem exists_hyperbolic_pair_hermitian {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    {σ : K ≃+* K} (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl K)
    {B : V → V → K} (hB : IsHermitianForm σ B) (h2 : 2 ≤ Module.finrank K V) :
    ∃ e f : V, e ≠ 0 ∧ B e e = 0 ∧ B f f = 0 ∧ B e f = 1 := by
  obtain ⟨e, he0, hee⟩ := exists_ne_zero_hermitian_eq_zero hσ hne hB h2
  obtain ⟨y, hy⟩ : ∃ y : V, B e y ≠ 0 := by
    by_contra h
    push Not at h
    exact he0 (hB.2.2.2 e h)
  let y₁ : V := (B e y)⁻¹ • y
  have hey₁ : B e y₁ = 1 := by rw [hB.2.1, inv_mul_cancel₀ hy]
  have hy₁e : B y₁ e = 1 := by rw [hB.2.2.1, hey₁, map_one]
  obtain ⟨c, hc⟩ := (hermitian_norm_trace_surjective σ hσ hne).2 _ (hermitian_self_fixed hB y₁)
  let f : V := y₁ - c • e
  refine ⟨e, f, he0, hee, ?_, ?_⟩
  · simp only [f, hermitian_sub_left hB, hermitian_sub_right hB, hermitian_smul_left hB, hB.2.1,
      hee, hey₁, hy₁e, mul_zero, mul_one, sub_zero]
    rw [← hc]
    ring
  · simp only [f, hermitian_sub_right hB, hB.2.1, hee, hey₁, mul_zero, sub_zero]

/-- Existence of a hyperbolic pair `(e, f)` for a quadratic form with nondegenerate polar form
in `dim ≥ 3`. -/
theorem exists_hyperbolic_pair_quadratic {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (Q : QuadraticForm K V) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (h3 : 3 ≤ Module.finrank K V) :
    ∃ e f : V, e ≠ 0 ∧ Q e = 0 ∧ Q f = 0 ∧ QuadraticMap.polarBilin Q e f = 1 := by
  obtain ⟨e, he0, hee⟩ := exists_ne_zero_quadratic_eq_zero Q h3
  obtain ⟨y, hy⟩ : ∃ y : V, QuadraticMap.polarBilin Q e y ≠ 0 := by
    by_contra h
    push Not at h
    exact he0 (hQ.1 e h)
  let y₁ : V := (QuadraticMap.polarBilin Q e y)⁻¹ • y
  have hey₁ : QuadraticMap.polarBilin Q e y₁ = 1 := by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hy]
  have hy₁e : QuadraticMap.polarBilin Q y₁ e = 1 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
    exact hey₁
  let f : V := y₁ + (-(Q y₁)) • e
  have he_self : QuadraticMap.polarBilin Q e e = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hee, smul_zero]
  have hpol : QuadraticMap.polarBilin Q y₁ ((-Q y₁) • e) = -Q y₁ := by
    rw [map_smul, smul_eq_mul, hy₁e, mul_one]
  refine ⟨e, f, he0, hee, ?_, ?_⟩
  · rw [QuadraticMap.map_add Q, QuadraticMap.map_smul Q (-Q y₁) e, hee, smul_zero, add_zero,
      ← QuadraticMap.polarBilin_apply_apply, hpol, add_neg_cancel]
  · simp only [f, map_add, map_smul, smul_eq_mul, he_self, mul_zero, add_zero, hey₁]

/-- `|ℙ(K^d)| ≥ |K|^{d - 1}` for `d ≥ 1`. -/
theorem card_PG_ge {K : Type*} [Field K] [Fintype K] {d : ℕ} (hd : 1 ≤ d) :
    Fintype.card K ^ (d - 1) ≤ Nat.card (ℙ K (Fin d → K)) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let φ : (Fin (d - 1) → K) → ℙ K (Fin d → K) := fun x =>
    Projectivization.mk K (fun i => if h : (i : ℕ) = 0 then (1 : K) else x ⟨i - 1, by omega⟩)
      (fun h => (one_ne_zero : (1 : K) ≠ 0) (by simpa [i₀] using congrFun h i₀))
  have hinj : Function.Injective φ := by
    intro x y h
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 h
    have hc0 : c • (1 : K) = 1 := by simpa [i₀] using congrFun hc i₀
    have hu1 : c = 1 := Units.ext (by simpa [Units.smul_def] using hc0)
    ext j
    have hj := congrFun hc ⟨j.1 + 1, by omega⟩
    have hj' : c • y j = x j := by simpa [Fin.eta] using hj
    rw [hu1, one_smul] at hj'
    exact hj'.symm
  have hle := Nat.card_le_card_of_injective φ hinj
  simpa [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_fin] using hle

/-- Unitary singular-point count lower bound: `|S_pts| ≥ q₀^{2d - 3}` for `d ≥ 2`, `|K| = q₀^2`. -/
theorem card_S_unitary_ge {p f d : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd : 2 ≤ d)
    (σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f))
    (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl _)
    (B : (Fin d → GaloisField p (2 * f)) → (Fin d → GaloisField p (2 * f)) → GaloisField p (2 * f))
    (hB : IsHermitianForm σ B) :
    (p ^ f) ^ (2 * d - 3) ≤
      Nat.card {P : ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) // B P.rep P.rep = 0} := by
  classical
  let _ : Fintype (GaloisField p (2 * f)) := Fintype.ofFinite _
  have hcardK : Fintype.card (GaloisField p (2 * f)) = (p ^ f) ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (2 * f) (by omega),
      mul_comm 2 f, pow_mul]
  have hdimV : Module.finrank (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) = d :=
    Module.finrank_fin_fun _
  obtain ⟨e, f₀, he0, hee, hff, hef⟩ := exists_hyperbolic_pair_hermitian hσ hne hB (by omega)
  have hfe : B f₀ e = 1 := by rw [hB.2.2.1, hef, map_one]
  let L₁ : (Fin d → GaloisField p (2 * f)) →ₗ[GaloisField p (2 * f)] GaloisField p (2 * f) :=
    { toFun := fun v => B e v, map_add' := hB.1 e, map_smul' := fun c v => hB.2.1 c e v }
  let L₂ : (Fin d → GaloisField p (2 * f)) →ₗ[GaloisField p (2 * f)] GaloisField p (2 * f) :=
    { toFun := fun v => B f₀ v, map_add' := hB.1 f₀, map_smul' := fun c v => hB.2.1 c f₀ v }
  let L : (Fin d → GaloisField p (2 * f)) →ₗ[GaloisField p (2 * f)]
      (GaloisField p (2 * f) × GaloisField p (2 * f)) := L₁.prod L₂
  have hLsurj : LinearMap.range L = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨a, b⟩
    refine ⟨b • e + a • f₀, ?_⟩
    ext <;> simp [L, L₁, L₂, hB.1, hB.2.1, hee, hff, hef, hfe]
  have hrank : Module.finrank (GaloisField p (2 * f)) (LinearMap.ker L) = d - 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker L
    rw [hLsurj, finrank_top, Module.finrank_prod, Module.finrank_self, hdimV] at h
    omega
  have hcardW : Nat.card (LinearMap.ker L) = (p ^ f) ^ (2 * (d - 2)) := by
    rw [Module.natCard_eq_pow_finrank (K := GaloisField p (2 * f)), hrank,
      Nat.card_eq_fintype_card, hcardK, ← pow_mul, mul_comm 2 (d - 2)]
  have hσσ : ∀ x : GaloisField p (2 * f), σ (σ x) = x := fun x => by
    conv_lhs => left; rw [← hσ]
    exact σ.symm_apply_apply x
  let K₀ : Subfield (GaloisField p (2 * f)) :=
    { carrier := {a | σ a = a}
      mul_mem' := by rintro a b ha hb; change σ (a * b) = a * b; rw [map_mul, ha, hb]
      one_mem' := map_one σ
      add_mem' := by rintro a b ha hb; change σ (a + b) = a + b; rw [map_add, ha, hb]
      zero_mem' := map_zero σ
      neg_mem' := by rintro a ha; change σ (-a) = -a; rw [map_neg, ha]
      inv_mem' := by rintro a ha; change σ a⁻¹ = a⁻¹; rw [map_inv₀, ha] }
  let tr : GaloisField p (2 * f) →ₗ[K₀] K₀ :=
    { toFun := fun x => ⟨x + σ x, by
        change σ (x + σ x) = x + σ x
        rw [map_add, hσσ, add_comm]⟩
      map_add' := fun x y => Subtype.ext (by simp [map_add]; ring)
      map_smul' := fun c x => Subtype.ext (by
        change (c : GaloisField p (2 * f)) * x + σ ((c : GaloisField p (2 * f)) * x) =
          (c : GaloisField p (2 * f)) * (x + σ x)
        rw [map_mul, c.2]; ring) }
  have htr_surj : LinearMap.range tr = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro a
    obtain ⟨x, hx⟩ := (hermitian_norm_trace_surjective σ hσ hne).2 a.1 a.2
    exact ⟨x, Subtype.ext hx⟩
  have : Finite K₀ := Subtype.finite
  let σA : GaloisField p (2 * f) ≃ₐ[K₀] GaloisField p (2 * f) :=
    { toRingEquiv := σ, commutes' := fun a => a.2 }
  have hfix : IntermediateField.fixedField (Subgroup.zpowers σA) = ⊥ := by
    rw [eq_bot_iff]
    rintro x hx
    exact IntermediateField.mem_bot.2 ⟨⟨x, hx ⟨σA, Subgroup.mem_zpowers σA⟩⟩, rfl⟩
  have hord : orderOf σA = 2 := by
    have h2 : σA ^ 2 = 1 := by ext x; change σA (σA x) = x; exact hσσ x
    have h1 : σA ≠ 1 := fun h => hne (RingEquiv.ext fun x => congrArg (fun g : GaloisField p (2 * f) ≃ₐ[K₀] GaloisField p (2 * f) => g x) h)
    rcases (Nat.dvd_prime (by norm_num)).1 (orderOf_dvd_of_pow_eq_one h2) with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) h1
    · exact h
  have hdimK₀ : Module.finrank K₀ (GaloisField p (2 * f)) = 2 := by
    have h1 := IntermediateField.finrank_fixedField_eq_card (Subgroup.zpowers σA)
    rw [hfix, Nat.card_zpowers, hord] at h1
    rw [← Module.finrank_mul_finrank K₀ (⊥ : IntermediateField K₀ (GaloisField p (2 * f))) _,
      IntermediateField.finrank_bot, one_mul, h1]
  have hcardK₀ : Nat.card K₀ = p ^ f := by
    have h1 := Module.natCard_eq_pow_finrank (K := K₀) (V := GaloisField p (2 * f))
    rw [hdimK₀, Nat.card_eq_fintype_card, hcardK] at h1
    exact Nat.pow_left_injective (by norm_num) h1.symm
  have hcard_kerTr : Nat.card (LinearMap.ker tr) = p ^ f := by
    have h := LinearMap.finrank_range_add_finrank_ker tr
    rw [htr_surj, finrank_top, Module.finrank_self, hdimK₀] at h
    rw [Module.natCard_eq_pow_finrank (K := K₀),
      show Module.finrank K₀ (LinearMap.ker tr) = 1 by omega, pow_one, hcardK₀]
  obtain ⟨c₀, hc₀⟩ := (hermitian_norm_trace_surjective σ hσ hne).2 1 (map_one σ)
  let ψ : LinearMap.ker L × LinearMap.ker tr →
      {P : ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) // B P.rep P.rep = 0} :=
    fun ⟨w, t⟩ =>
    let v : Fin d → GaloisField p (2 * f) := e + (-(B w.1 w.1) * c₀ + t.1) • f₀ + w.1
    have hv0 : v ≠ 0 := fun h0 => by
      have hbf : B f₀ v = 0 := by rw [h0, hermitian_zero_right hB f₀]
      have hw2 : B f₀ w.1 = 0 := (Prod.ext_iff.1 (LinearMap.mem_ker.1 w.2)).2
      rw [hB.1, hB.1, hB.2.1, hfe, hff, mul_zero, add_zero, hw2, add_zero] at hbf
      exact one_ne_zero hbf
    have hbv : B v v = 0 := by
      have hw1 : B e w.1 = 0 := (Prod.ext_iff.1 (LinearMap.mem_ker.1 w.2)).1
      have hw2 : B f₀ w.1 = 0 := (Prod.ext_iff.1 (LinearMap.mem_ker.1 w.2)).2
      have hwe : B w.1 e = 0 := by rw [hB.2.2.1, hw1, map_zero]
      have hwf : B w.1 f₀ = 0 := by rw [hB.2.2.1, hw2, map_zero]
      set μ := -(B w.1 w.1) * c₀ + t.1
      have htr0 : t.1 + σ t.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 t.2)
      have hsum : μ + σ μ = -(B w.1 w.1) := by
        simp only [μ, map_add, map_mul, map_neg, hermitian_self_fixed hB w.1]
        have : -(B w.1 w.1) * c₀ + t.1 + (-(B w.1 w.1) * σ c₀ + σ t.1) =
            -(B w.1 w.1) * (c₀ + σ c₀) + (t.1 + σ t.1) := by ring
        rw [this, hc₀, mul_one, htr0, add_zero]
      calc B v v = B (e + μ • f₀ + w.1) (e + μ • f₀ + w.1) := rfl
        _ = (B e e + B e (μ • f₀) + B e w.1) +
            (B (μ • f₀) e + B (μ • f₀) (μ • f₀) + B (μ • f₀) w.1) +
            (B w.1 e + B w.1 (μ • f₀) + B w.1 w.1) := by
          simp only [hermitian_add_left hB, hB.1]
        _ = μ + σ μ + B w.1 w.1 := by
          rw [hee, hB.2.1, hef, mul_one, hw1, hermitian_smul_left hB, hfe, mul_one,
            hermitian_smul_left hB, hB.2.1, hff, mul_zero, mul_zero,
            hermitian_smul_left hB, hw2, mul_zero, hwe, hB.2.1, hwf, mul_zero]
          ring
        _ = 0 := by rw [hsum, neg_add_cancel]
    have hrep : B (Projectivization.mk _ v hv0).rep (Projectivization.mk _ v hv0).rep = 0 := by
      obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff (GaloisField p (2 * f)) _ _
          (Projectivization.rep_ne_zero _) hv0).1 (Projectivization.mk_rep _)
      rw [← hu, Units.smul_def, hB.2.1, hermitian_smul_left hB, hbv, mul_zero, mul_zero]
    ⟨Projectivization.mk _ v hv0, hrep⟩
  have hinj : Function.Injective ψ := by
    rintro ⟨w₁, t₁⟩ ⟨w₂, t₂⟩ h
    have hmk := congrArg Subtype.val h
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).1 hmk
    have hw_f : ∀ w : LinearMap.ker L, ∀ c : GaloisField p (2 * f),
        B f₀ (e + c • f₀ + w.1) = 1 := fun w c => by
      have hwf : B f₀ w.1 = 0 := (Prod.ext_iff.1 (LinearMap.mem_ker.1 w.2)).2
      rw [hB.1, hB.1, hB.2.1, hfe, hff, mul_zero, add_zero, hwf, add_zero]
    have hw_e : ∀ w : LinearMap.ker L, ∀ c : GaloisField p (2 * f),
        B e (e + c • f₀ + w.1) = c := fun w c => by
      have hwe : B e w.1 = 0 := (Prod.ext_iff.1 (LinearMap.mem_ker.1 w.2)).1
      rw [hB.1, hB.1, hB.2.1, hee, hef, mul_one, zero_add, hwe, add_zero]
    have hbf := congrArg (B f₀) hu
    rw [Units.smul_def, hB.2.1, hw_f, hw_f, mul_one] at hbf
    have hu1 : u = 1 := Units.ext (by simpa using hbf)
    rw [hu1, one_smul] at hu
    have hbe := congrArg (B e) hu
    rw [hw_e, hw_e] at hbe
    have hw_eq : w₁ = w₂ := Subtype.ext (by
      have := congrArg (fun x => x - (e + (-(B w₁.1 w₁.1) * c₀ + t₁.1) • f₀)) hu
      rw [hbe] at this
      simpa [add_assoc] using this.symm)
    subst hw_eq
    have ht_eq : t₁ = t₂ := Subtype.ext (by
      have : -(B w₁.1 w₁.1) * c₀ + t₂.1 = -(B w₁.1 w₁.1) * c₀ + t₁.1 := hbe
      exact add_left_cancel this.symm)
    exact Prod.ext rfl ht_eq
  have hle := Nat.card_le_card_of_injective ψ hinj
  rw [Nat.card_prod, hcardW, hcard_kerTr, ← pow_succ] at hle
  have hexp : 2 * (d - 2) + 1 = 2 * d - 3 := by omega
  rwa [hexp] at hle

/-- Orthogonal singular-point count lower bound: `|S_pts| ≥ q^{d - 2}` for `d ≥ 3`. -/
theorem card_S_orth_ge {p e d : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd : 3 ≤ d)
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) :
    (p ^ e) ^ (d - 2) ≤
      Nat.card {P : ℙ (GaloisField p e) (Fin d → GaloisField p e) // Q P.rep = 0} := by
  classical
  let _ : Fintype (GaloisField p e) := Fintype.ofFinite _
  have hcardK : Fintype.card (GaloisField p e) = p ^ e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e (by omega)]
  have hdimV : Module.finrank (GaloisField p e) (Fin d → GaloisField p e) = d :=
    Module.finrank_fin_fun _
  obtain ⟨e₀, f₀, he0, hee, hff, hef⟩ := exists_hyperbolic_pair_quadratic Q hQ (by omega)
  let B := QuadraticMap.polarBilin Q
  let L : (Fin d → GaloisField p e) →ₗ[GaloisField p e]
      (GaloisField p e × GaloisField p e) := (B e₀).prod (B f₀)
  have he_self : B e₀ e₀ = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hee, smul_zero]
  have hf_self : B f₀ f₀ = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hff, smul_zero]
  have hfe : B f₀ e₀ = 1 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
    exact hef
  have hLsurj : LinearMap.range L = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨a, b⟩
    refine ⟨b • e₀ + a • f₀, ?_⟩
    ext
    · change B e₀ (b • e₀ + a • f₀) = a
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, he_self, hef, mul_zero,
        zero_add, mul_one]
    · change B f₀ (b • e₀ + a • f₀) = b
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hfe, hf_self, mul_one,
        mul_zero, add_zero]
  have hrank : Module.finrank (GaloisField p e) (LinearMap.ker L) = d - 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker L
    rw [hLsurj, finrank_top, Module.finrank_prod, Module.finrank_self, hdimV] at h
    omega
  have hcardW : Nat.card (LinearMap.ker L) = (p ^ e) ^ (d - 2) := by
    rw [Module.natCard_eq_pow_finrank (K := GaloisField p e), hrank,
      Nat.card_eq_fintype_card, hcardK]
  let ψ : LinearMap.ker L →
      {P : ℙ (GaloisField p e) (Fin d → GaloisField p e) // Q P.rep = 0} := fun w =>
    let v : Fin d → GaloisField p e := e₀ + (-Q w.1) • f₀ + w.1
    have hv0 : v ≠ 0 := fun h0 => by
      have hbf : B f₀ v = 0 := by rw [h0, map_zero]
      have hw2 : B f₀ w.1 = 0 := (Prod.ext_iff.1 (LinearMap.mem_ker.1 w.2)).2
      rw [map_add, map_add, map_smul, smul_eq_mul, hfe, hf_self, mul_zero, add_zero, hw2,
        add_zero] at hbf
      exact one_ne_zero hbf
    have hqv : Q v = 0 := by
      have hw1 : B e₀ w.1 = 0 := (Prod.ext_iff.1 (LinearMap.mem_ker.1 w.2)).1
      have hw2 : B f₀ w.1 = 0 := (Prod.ext_iff.1 (LinearMap.mem_ker.1 w.2)).2
      have hB1 : B (e₀ + (-Q w.1) • f₀) w.1 = 0 := by
        rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hw1, hw2,
          mul_zero, add_zero]
      have hB2 : B e₀ ((-Q w.1) • f₀) = -Q w.1 := by
        rw [map_smul, smul_eq_mul, hef, mul_one]
      have hq1 : Q (e₀ + (-Q w.1) • f₀) = -Q w.1 := by
        rw [QuadraticMap.map_add Q, QuadraticMap.map_smul Q (-Q w.1) f₀, hee, hff, smul_zero,
          add_zero, zero_add, ← QuadraticMap.polarBilin_apply_apply]
        exact hB2
      rw [show v = (e₀ + (-Q w.1) • f₀) + w.1 from rfl, QuadraticMap.map_add Q,
        hq1, ← QuadraticMap.polarBilin_apply_apply, hB1, add_zero, neg_add_cancel]
    have hrep : Q (Projectivization.mk _ v hv0).rep = 0 := by
      obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff (GaloisField p e) _ _
          (Projectivization.rep_ne_zero _) hv0).1 (Projectivization.mk_rep _)
      rw [← hu, Units.smul_def, QuadraticMap.map_smul, hqv, smul_zero]
    ⟨Projectivization.mk _ v hv0, hrep⟩
  have hinj : Function.Injective ψ := by
    intro w₁ w₂ h
    have hmk := congrArg Subtype.val h
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).1 hmk
    have hw_f : ∀ w : LinearMap.ker L, B f₀ (e₀ + (-Q w.1) • f₀ + w.1) = 1 := fun w => by
      have hwf : B f₀ w.1 = 0 := (Prod.ext_iff.1 (LinearMap.mem_ker.1 w.2)).2
      rw [map_add, map_add, map_smul, smul_eq_mul, hfe, hf_self, mul_zero, add_zero, hwf, add_zero]
    have hw_e : ∀ w : LinearMap.ker L, B e₀ (e₀ + (-Q w.1) • f₀ + w.1) = -Q w.1 := fun w => by
      have hwe : B e₀ w.1 = 0 := (Prod.ext_iff.1 (LinearMap.mem_ker.1 w.2)).1
      rw [map_add, map_add, map_smul, smul_eq_mul, he_self, hef, mul_one, zero_add, hwe, add_zero]
    have hbf := congrArg (B f₀) hu
    rw [Units.smul_def, map_smul, smul_eq_mul, hw_f, hw_f, mul_one] at hbf
    have hu1 : u = 1 := Units.ext (by simpa using hbf)
    rw [hu1, one_smul] at hu
    have hbe := congrArg (B e₀) hu
    rw [hw_e, hw_e] at hbe
    exact Subtype.ext (by
      have := congrArg (fun x => x - (e₀ + (-Q w₁.1) • f₀)) hu
      rw [hbe] at this
      simpa [add_assoc] using this.symm)
  have hle := Nat.card_le_card_of_injective ψ hinj
  rwa [hcardW] at hle

end ChevalleySingular

/-! ## Part 2: Finite-field helpers and `C₆` / `C₇` order bounds -/

section FieldAndAschbacherBounds

open scoped commutatorElement Pointwise

/-- Canonical ring isomorphism `ZMod p ≃+* GaloisField p 1`. -/
noncomputable def zmodRingEquivGaloisFieldOne (p : ℕ) [Fact p.Prime] :
    ZMod p ≃+* GaloisField p 1 :=
  let _ : Fintype (GaloisField p 1) := Fintype.ofFinite _
  FiniteField.ringEquivOfCardEq
    (by rw [ZMod.card, Fintype.card_eq_nat_card, GaloisField.card p 1 (by norm_num), pow_one])

/-- Cardinality of `GL(V)` is strictly less than `|K|^(dim V)^2` when `dim V ≥ 1`. -/
theorem card_GLV_lt_pow {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [Finite V] (hd : 1 ≤ Module.finrank K V) :
    Nat.card (GLV K V) < Fintype.card K ^ (Module.finrank K V * Module.finrank K V) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let b := Module.Basis.ofVectorSpace K V
  let ι_idx := Module.Basis.ofVectorSpaceIndex K V
  let _ : Fintype ι_idx := Fintype.ofFinite ι_idx
  have hcard_idx : Fintype.card ι_idx = Module.finrank K V :=
    (Module.finrank_eq_card_basis b).symm
  have hne : Nonempty ι_idx := by
    rw [← Fintype.card_pos_iff, hcard_idx]
    omega
  let s : Finset (ι_idx → V) := Finset.univ.erase 0
  let f : GLV K V → s := fun g =>
    ⟨fun i => g.1 (b i), Finset.mem_erase.2 ⟨fun h0 => by
      obtain ⟨L, hL⟩ := g.2
      have h0' : L (b hne.some) = 0 := by
        have hg0 : g.1 (b hne.some) = 0 := congrFun h0 hne.some
        rw [← hL] at hg0
        exact hg0
      exact b.ne_zero hne.some (L.injective (h0'.trans L.map_zero.symm)),
      Finset.mem_univ _⟩⟩
  have hinj : Function.Injective f := by
    intro g₁ g₂ h
    obtain ⟨L₁, hL₁⟩ := g₁.2
    obtain ⟨L₂, hL₂⟩ := g₂.2
    have hL : L₁ = L₂ := LinearEquiv.toLinearMap_injective (b.ext fun i => by
      have hi := congrFun (congrArg Subtype.val h) i
      change g₁.1 (b i) = g₂.1 (b i) at hi
      rwa [← hL₁, ← hL₂] at hi)
    exact Subtype.ext (by rw [← hL₁, ← hL₂, hL])
  have hle := Nat.card_le_card_of_injective f hinj
  have hlt : Nat.card s < Fintype.card (ι_idx → V) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Finset.card_erase_lt_of_mem (Finset.mem_univ 0)
  have hcardV : Fintype.card (ι_idx → V) =
      Fintype.card K ^ (Module.finrank K V * Module.finrank K V) := by
    rw [Fintype.card_fun, hcard_idx, Fintype.card_eq_nat_card,
      Module.natCard_eq_pow_finrank (K := K) (V := V), Nat.card_eq_fintype_card, ← pow_mul]
  exact (hle.trans_lt hlt).trans_eq hcardV

/-- Upper bound `|ΓL_d(𝔽_{p^f})| ≤ f * ((p^f)^(d^2) - 1)` for `1 ≤ f, 1 ≤ d`. -/
theorem card_GammaL_le {p f d : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd : 1 ≤ d) :
    Nat.card (GammaL (GaloisField p f) (Fin d → GaloisField p f)) ≤
      f * ((p ^ f) ^ (d * d) - 1) := by
  let _ : Fintype (GaloisField p f) := Fintype.ofFinite _
  let K := GaloisField p f
  let V := Fin d → K
  let _ : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, hd⟩)⟩⟩
  let _ : Finite (K ≃+* K) := Finite.of_injective _ DFunLike.coe_injective
  let ψ := gammaSigma K V
  have hkm := Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv] at hkm
  have hrange : Nat.card ψ.range ≤ f := by
    have hle := Nat.card_le_card_of_injective ψ.range.subtype ψ.range.subtype_injective
    rwa [card_ringAut_galoisField p (by omega : f ≠ 0)] at hle
  have hker : Nat.card ψ.ker = Nat.card (GLV K V) := by
    refine Nat.card_congr (Equiv.ofBijective
      (fun x => ⟨x.1.1, (mem_ker_gammaSigma x.1).1 x.2⟩) ⟨?_, ?_⟩)
    · intro a b h; exact Subtype.ext (Subtype.ext (congrArg (fun z : GLV K V => (z : Perm V)) h))
    · rintro ⟨g, hg⟩
      exact ⟨⟨⟨g, GLV_le_GammaL K V hg⟩, (mem_ker_gammaSigma ⟨g, GLV_le_GammaL K V hg⟩).2 hg⟩,
        rfl⟩
  have hgl : Nat.card (GLV K V) ≤ (p ^ f) ^ (d * d) - 1 := by
    have hlt := card_GLV_lt_pow (K := K) (V := V) (by rw [Module.finrank_fin_fun]; exact hd)
    rw [Module.finrank_fin_fun, Fintype.card_eq_nat_card, GaloisField.card p f (by omega)] at hlt
    exact Nat.le_sub_one_of_lt hlt
  rw [hkm, hker]
  exact Nat.mul_le_mul hrange hgl

/-- For `2 ≤ dim V`, `(projHom K V).ker = (scalarHom K V).range`. -/
theorem gammaL_ker_projHom_eq_scalars {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Nontrivial V] (hd : 2 ≤ Module.finrank K V) :
    (projHom K V).ker = (scalarHom K V).range := by
  refine le_antisymm ?_ (scalars_le_ker (K := K) (V := V))
  intro g hg
  have hfix : ∀ v : V, v ≠ 0 → ∃ a : K, g.1 v = a • v := fun v hv => by
    have hP := congrFun (congrArg Equiv.toFun hg) (Projectivization.mk K v hv)
    have hmk : Projectivization.mk K (g.1 v) (by
        intro h0; exact hv (g.1.injective (h0.trans (GammaL_map_zero K V g.2).symm))) =
        Projectivization.mk K v hv := hP
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K (g.1 v) v _ hv).1 hmk
    exact ⟨a, ha.symm⟩
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  have hspan_top : K ∙ u ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank K (K ∙ u) = 1 := finrank_span_singleton hu
    rw [htop, finrank_top] at h1
    omega
  obtain ⟨w, hw⟩ : ∃ w : V, w ∉ K ∙ u := by
    by_contra h
    push Not at h
    exact hspan_top (eq_top_iff.2 fun x _ => h x)
  have hw0 : w ≠ 0 := fun h0 => hw (h0 ▸ Submodule.zero_mem _)
  obtain ⟨a, ha⟩ := hfix u hu
  have ha0 : a ≠ 0 := fun h0 => by
    have hgu : g.1 u ≠ 0 := fun hz => hu (g.1.injective (hz.trans (GammaL_map_zero K V g.2).symm))
    apply hgu; rw [ha, h0, zero_smul]
  have hpair : ∀ x : V, x ∉ K ∙ u → g.1 x = a • x := fun x hx => by
    have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ Submodule.zero_mem _)
    have hux0 : u + x ≠ 0 := fun h0 => hx (by
      have : x = (-1 : K) • u := by
        rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_right h0
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    obtain ⟨b, hb⟩ := hfix x hx0
    obtain ⟨c, hc⟩ := hfix (u + x) hux0
    obtain ⟨_, hadd, -⟩ := g.2
    have hadd_eq : g.1 (u + x) = g.1 u + g.1 x := hadd u x
    rw [hc, ha, hb, smul_add] at hadd_eq
    have hlin : (c - a) • u = (b - c) • x := by
      rw [sub_smul, sub_smul]
      have hsub : c • u - a • u + c • x = b • x := by
        calc c • u - a • u + c • x = (c • u + c • x) - a • u := by abel
          _ = (a • u + b • x) - a • u := by rw [hadd_eq]
          _ = b • x := by abel
      exact eq_sub_of_add_eq hsub
    by_cases hbc : b - c = 0
    · have hca : c - a = 0 := by
        have hz : (c - a) • u = 0 := by rw [hlin, hbc, zero_smul]
        exact (smul_eq_zero.1 hz).resolve_right hu
      rw [hb, sub_eq_zero.1 hbc, sub_eq_zero.1 hca]
    · exact False.elim (hx (Submodule.mem_span_singleton.2 ⟨(b - c)⁻¹ * (c - a), by
        calc ((b - c)⁻¹ * (c - a)) • u = (b - c)⁻¹ • ((c - a) • u) := mul_smul _ _ _
          _ = (b - c)⁻¹ • ((b - c) • x) := by rw [hlin]
          _ = x := by rw [smul_smul, inv_mul_cancel₀ hbc, one_smul]⟩))
  have haw : g.1 w = a • w := hpair w hw
  have hall : ∀ x : V, g.1 x = a • x := fun x => by
    by_cases hx : x ∈ K ∙ u
    · obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 hx
      have hkw : k • u + w ∉ K ∙ u := fun hmem => hw (by
        have := (K ∙ u).sub_mem hmem ((K ∙ u).smul_mem k (Submodule.mem_span_singleton_self u))
        simpa using this)
      have hsum := hpair (k • u + w) hkw
      obtain ⟨_, hadd, -⟩ := g.2
      rw [hadd (k • u) w, haw, smul_add] at hsum
      have hku := add_right_cancel hsum
      rw [hku]
    · exact hpair x hx
  refine ⟨Units.mk0 a ha0, Subtype.ext (Equiv.ext fun x => ?_)⟩
  change ((scalarHom K V (Units.mk0 a ha0) : GammaL K V) : Perm V) x = g.1 x
  rw [hall x]
  rfl

/-- Exact cardinality splitting `|M| = |M ∩ scalars| * |projImage(M)|` for `M ≤ ΓL(K, V)` (`2 ≤ dim V`). -/
theorem card_subgroup_GammaL_eq {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Finite V] [Nontrivial V]
    (hd2 : 2 ≤ Module.finrank K V)
    {M : Subgroup (Perm V)} (hM : M ≤ GammaL K V) :
    Nat.card M =
      Nat.card (M ⊓ (scalarHom K V).range.map (GammaL K V).subtype : Subgroup (Perm V)) *
      Nat.card ((M.subgroupOf (GammaL K V)).map (projHom K V)) := by
  classical
  let M' := M.subgroupOf (GammaL K V)
  let φ := (projHom K V).comp M'.subtype
  let _ : Finite (GammaL K V) := inferInstance
  let _ : Finite φ.ker := inferInstance
  have hcardM : Nat.card M = Nat.card M' :=
    Nat.card_congr (Equiv.ofBijective (fun x => ⟨⟨x.1, hM x.2⟩, x.2⟩)
      ⟨fun _ _ h => Subtype.ext (congrArg (fun z : M' => ((z.1 : GammaL K V) : Perm V)) h),
       fun y => ⟨⟨y.1.1, y.2⟩, rfl⟩⟩)
  have hkm : Nat.card M' = Nat.card φ.range * Nat.card φ.ker := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv] at h
    exact h
  have hrange : φ.range = M'.map (projHom K V) := by
    ext x; simp [φ, MonoidHom.mem_range, Subgroup.mem_map]
  have hker : Nat.card φ.ker =
      Nat.card (M ⊓ (scalarHom K V).range.map (GammaL K V).subtype : Subgroup (Perm V)) := by
    refine Nat.card_congr (Equiv.ofBijective
      (fun x => ⟨x.1.1.1, x.1.2, by
        have hmem : x.1.1 ∈ (projHom K V).ker := x.2
        rw [gammaL_ker_projHom_eq_scalars hd2] at hmem
        exact ⟨x.1.1, hmem, rfl⟩⟩) ⟨?_, ?_⟩)
    · intro a b h
      exact Subtype.ext (Subtype.ext (Subtype.ext (congrArg
        (fun z : (M ⊓ (scalarHom K V).range.map (GammaL K V).subtype : Subgroup (Perm V)) => z.1) h)))
    · rintro ⟨g, hgM, sc, ⟨c, rfl⟩, hsc⟩
      have hgΓ := hM hgM
      refine ⟨⟨⟨⟨g, hgΓ⟩, hgM⟩, ?_⟩, rfl⟩
      change projHom K V ⟨g, hgΓ⟩ = 1
      have heq : (⟨g, hgΓ⟩ : GammaL K V) = scalarHom K V c := Subtype.ext hsc.symm
      rw [heq, @projHom_scalarHom K V _ _ _ _ c]
  rw [hcardM, hkm, hrange, hker, mul_comm]

/-- For any subgroup `M ≤ ΓL(K, V)` with `2 ≤ dim V`, `|M| ≤ (|K| - 1) * |projImage(M)|`. -/
theorem card_subgroup_GammaL_le_mul_proj {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Finite V] [Nontrivial V]
    (hd2 : 2 ≤ Module.finrank K V)
    {M : Subgroup (Perm V)} (hM : M ≤ GammaL K V) :
    Nat.card M ≤ (Fintype.card K - 1) *
      Nat.card ((M.subgroupOf (GammaL K V)).map (projHom K V)) := by
  classical
  rw [card_subgroup_GammaL_eq hd2 hM]
  refine Nat.mul_le_mul_right _ ?_
  let S : Subgroup (Perm V) := M ⊓ (scalarHom K V).range.map (GammaL K V).subtype
  let _ : Finite S := inferInstance
  have hsc_inj : Function.Injective (scalarHom K V) := by
    intro a b h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hv' : (a : K) • v = (b : K) • v :=
      congrFun (congrArg (fun z : GammaL K V => ((z : Perm V) : V → V)) h) v
    have hsub : ((a : K) - (b : K)) • v = 0 := by rw [sub_smul, hv', sub_self]
    exact Units.ext (sub_eq_zero.1 ((smul_eq_zero.1 hsub).resolve_right hv))
  have hmap : Nat.card S ≤ Nat.card (scalarHom K V).range := by
    refine Nat.card_le_card_of_injective
      (fun x => ⟨⟨x.1, hM x.2.1⟩, by
        obtain ⟨sc, ⟨c, rfl⟩, hsc⟩ := x.2.2
        exact ⟨c, Subtype.ext hsc⟩⟩) ?_
    intro a b h
    exact Subtype.ext (congrArg (fun z : (scalarHom K V).range => (z.1 : Perm V)) h)
  have hsc : Nat.card (scalarHom K V).range = Nat.card Kˣ := by
    refine Nat.card_congr (Equiv.ofBijective (fun c : Kˣ => (⟨scalarHom K V c, c, rfl⟩ :
        (scalarHom K V).range)) ⟨fun a b h => hsc_inj (congrArg Subtype.val h), fun y => ?_⟩).symm
    rcases y with ⟨y, c, rfl⟩
    exact ⟨c, rfl⟩
  rw [hsc, Nat.card_eq_fintype_card (α := Kˣ), Fintype.card_units] at hmap
  exact hmap

/-- If `H ≤ PΓL(K, V)` (`2 ≤ dim V`) lifts to `G_lift = (H.comap projHom).map subtype`, then
`|G_lift| = (|K| - 1) * |H|` and `proj(G_lift) = H`. -/
theorem lift_PGammaL_card_and_proj {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Finite V] [Nontrivial V]
    (hd2 : 2 ≤ Module.finrank K V)
    {H : Subgroup (Perm (ℙ K V))} (hH : H ≤ PGammaL K V) :
    let G_lift : Subgroup (Perm V) :=
      (H.comap (projHom K V)).map (GammaL K V).subtype
    Nat.card G_lift = (Fintype.card K - 1) * Nat.card H ∧
      (G_lift.subgroupOf (GammaL K V)).map (projHom K V) = H := by
  classical
  intro G_lift
  have hsub : G_lift.subgroupOf (GammaL K V) = H.comap (projHom K V) := by
    ext g
    simp [G_lift, Subgroup.mem_subgroupOf, Subgroup.mem_map]
  have hproj : (G_lift.subgroupOf (GammaL K V)).map (projHom K V) = H := by
    rw [hsub, Subgroup.map_comap_eq, ← @PGammaL_eq_range K V _ _ _, inf_of_le_right hH]
  refine ⟨?_, hproj⟩
  let φ := (projHom K V).comp (H.comap (projHom K V)).subtype
  have hcardG : Nat.card G_lift = Nat.card (H.comap (projHom K V)) :=
    Subgroup.card_map_of_injective (Subgroup.subtype_injective _)
  have hkm := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv] at hkm
  have hrange : φ.range = H := by
    ext x
    constructor
    · rintro ⟨⟨g, hg⟩, rfl⟩; exact hg
    · intro hx
      have hP : x ∈ (projHom K V).range := by rw [← @PGammaL_eq_range K V _ _ _]; exact hH hx
      obtain ⟨g, rfl⟩ := hP
      exact ⟨⟨g, hx⟩, rfl⟩
  have hker_eq : φ.ker.map (H.comap (projHom K V)).subtype = (scalarHom K V).range := by
    ext g
    constructor
    · rintro ⟨⟨g', hg'⟩, hker, rfl⟩
      have hmem : g' ∈ (projHom K V).ker := hker
      rwa [gammaL_ker_projHom_eq_scalars hd2] at hmem
    · rintro ⟨c, rfl⟩
      have hmem : scalarHom K V c ∈ H.comap (projHom K V) := by
        change projHom K V (scalarHom K V c) ∈ H
        rw [@projHom_scalarHom K V _ _ _ _ c]
        exact H.one_mem
      refine ⟨⟨scalarHom K V c, hmem⟩, ?_, rfl⟩
      change projHom K V (scalarHom K V c) = 1
      exact @projHom_scalarHom K V _ _ _ _ c
  have hker_card : Nat.card φ.ker = Fintype.card K - 1 := by
    have h1 : Nat.card φ.ker = Nat.card (φ.ker.map (H.comap (projHom K V)).subtype) :=
      (Subgroup.card_map_of_injective (Subgroup.subtype_injective _)).symm
    rw [h1, hker_eq]
    have hsc_inj : Function.Injective (scalarHom K V) := by
      intro a b h
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have hv' : (a : K) • v = (b : K) • v :=
        congrFun (congrArg (fun z : GammaL K V => ((z : Perm V) : V → V)) h) v
      have hsub : ((a : K) - (b : K)) • v = 0 := by rw [sub_smul, hv', sub_self]
      exact Units.ext (sub_eq_zero.1 ((smul_eq_zero.1 hsub).resolve_right hv))
    have hsc : Nat.card (scalarHom K V).range = Nat.card Kˣ := by
      refine Nat.card_congr (Equiv.ofBijective (fun c : Kˣ => (⟨scalarHom K V c, c, rfl⟩ :
          (scalarHom K V).range)) ⟨fun a b h => hsc_inj (congrArg Subtype.val h), fun y => ?_⟩).symm
      rcases y with ⟨y, c, rfl⟩
      exact ⟨c, rfl⟩
    rw [hsc, Nat.card_eq_fintype_card (α := Kˣ), Fintype.card_units]
  rw [hcardG, hkm, hrange, hker_card, mul_comm]

/-- For a subfield `K₀` of `GaloisField p f`, produce `f₀` (`1 ≤ f₀`, `f₀ ∣ f`, `f₀ < f` if
`K₀ ≠ ⊤`) and a ring isomorphism `K₀ ≃+* GaloisField p f₀`. -/
theorem subfield_card_galoisField {p f : ℕ} [Fact p.Prime] (hf : 1 ≤ f)
    (K₀ : Subfield (GaloisField p f)) :
    ∃ f₀ : ℕ, 1 ≤ f₀ ∧ f₀ ∣ f ∧ (K₀ ≠ ⊤ → f₀ < f) ∧
      Nat.card K₀ = p ^ f₀ ∧ Nonempty (K₀ ≃+* GaloisField p f₀) := by
  let _ : Fintype K₀ := Fintype.ofFinite K₀
  let _ : Fintype (GaloisField p f) := Fintype.ofFinite _
  let _ : CharP K₀ p := ⟨fun n => by
    rw [← Subtype.coe_inj]
    change ((n : K₀) : GaloisField p f) = 0 ↔ p ∣ n
    simp [CharP.cast_eq_zero_iff (GaloisField p f) p]⟩
  obtain ⟨f₀, _, hcard⟩ := FiniteField.card K₀ p
  have hf₀ : 1 ≤ (f₀ : ℕ) := f₀.pos
  have hp_gt1 : 1 < p := (Fact.out (p := Nat.Prime p)).one_lt
  have hdvd : (f₀ : ℕ) ∣ f := by
    have hm := Module.natCard_eq_pow_finrank (K := K₀) (V := GaloisField p f)
    rw [GaloisField.card p f (by omega), Nat.card_eq_fintype_card, hcard, ← pow_mul] at hm
    exact ⟨Module.finrank K₀ (GaloisField p f),
      Nat.pow_right_injective hp_gt1 hm⟩
  have hlt : K₀ ≠ ⊤ → (f₀ : ℕ) < f := by
    intro hne
    have hle : (f₀ : ℕ) ≤ f := Nat.le_of_dvd (by omega) hdvd
    refine lt_of_le_of_ne hle fun heq => hne ?_
    rw [eq_top_iff]
    intro x _
    have hc : Fintype.card K₀ = Fintype.card (GaloisField p f) := by
      rw [hcard, heq, Fintype.card_eq_nat_card, GaloisField.card p f (by omega)]
    have hsurj : Function.Surjective (K₀.subtype) :=
      ((Fintype.bijective_iff_injective_and_card (K₀.subtype : K₀ → GaloisField p f)).2
        ⟨Subtype.coe_injective, hc⟩).2
    obtain ⟨y, hy⟩ := hsurj x
    exact hy ▸ y.2
  let _ : Fintype (GaloisField p f₀) := Fintype.ofFinite _
  have heq : Fintype.card K₀ = Fintype.card (GaloisField p f₀) := by
    rw [hcard, Fintype.card_eq_nat_card, GaloisField.card p f₀ f₀.ne_zero]
  exact ⟨f₀, hf₀, hdvd, hlt, by rw [Nat.card_eq_fintype_card, hcard],
    ⟨FiniteField.ringEquivOfCardEq heq⟩⟩

private def unitRootsSubgroup (K : Type*) [Field K] (r : ℕ) : Subgroup Kˣ where
  carrier := {u | u ^ r = 1}
  one_mem' := one_pow r
  mul_mem' ha hb := by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [mul_pow, ha, hb, mul_one]
  inv_mem' ha := by simp only [Set.mem_ofPred_eq] at ha ⊢; rw [inv_pow, ha, inv_one]

private lemma card_unitRootsSubgroup_le (K : Type*) [Field K] [Fintype K] (r : ℕ) (hr : 0 < r) :
    Nat.card (unitRootsSubgroup K r) ≤ r := by
  classical
  let P : Polynomial K := Polynomial.X ^ r - 1
  have hP0 : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hr 1
  have hroots : ∀ u : unitRootsSubgroup K r, (u.1 : K) ∈ P.roots := fun u => by
    rw [Polynomial.mem_roots hP0, Polynomial.IsRoot, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      ← Units.val_pow_eq_pow_val, u.2, Units.val_one, sub_self]
  let fU : unitRootsSubgroup K r → P.roots.toFinset :=
    fun u => ⟨(u.1 : K), Multiset.mem_toFinset.2 (hroots u)⟩
  have hinj : Function.Injective fU := fun a b h =>
    Subtype.ext (Units.ext (congrArg (fun x : P.roots.toFinset => (x : K)) h))
  let _ : Finite (unitRootsSubgroup K r) := inferInstance
  let _ : Fintype (unitRootsSubgroup K r) := Fintype.ofFinite _
  have hle := Nat.card_le_card_of_injective fU hinj
  rw [Nat.card_eq_fintype_card (α := P.roots.toFinset), Fintype.card_coe] at hle
  have hcard_roots : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  have hdeg : P.natDegree ≤ r := le_trans (Polynomial.natDegree_sub_le _ _)
    (by simp)
  exact hle.trans ((Multiset.toFinset_card_le P.roots).trans (hcard_roots.trans hdeg))

@[instance_reducible]
private def elemAbelianZModModule (Q₀ : Type*) [CommGroup Q₀] (r : ℕ) (hr : 1 < r)
    (hexp : ∀ q : Q₀, q ^ r = 1) : Module (ZMod r) (Additive Q₀) :=
  let _ : Fact (1 < r) := ⟨hr⟩
  have hQ_rsmul : ∀ q : Additive Q₀, r • q = 0 := fun q => hexp (Additive.toMul q)
  have hQ_mod : ∀ (n : ℕ) (q : Additive Q₀), n • q = (n % r) • q := fun n q => by
    calc n • q = (r * (n / r) + n % r) • q := by rw [Nat.div_add_mod]
      _ = (n % r) • q := by rw [add_nsmul, mul_nsmul', hQ_rsmul, zero_add]
  { smul := fun a q => a.val • q
    one_smul := fun q => by change (1 : ZMod r).val • q = q; rw [ZMod.val_one, one_nsmul]
    mul_smul := fun a b q => by
      change (a * b).val • q = a.val • (b.val • q)
      rw [ZMod.val_mul, ← hQ_mod, mul_nsmul']
    smul_zero := fun a => nsmul_zero a.val
    smul_add := fun a q₁ q₂ => nsmul_add q₁ q₂ a.val
    add_smul := fun a b q => by
      change (a + b).val • q = a.val • q + b.val • q
      rw [ZMod.val_add, ← hQ_mod, add_nsmul]
    zero_smul := fun q => by change (0 : ZMod r).val • q = 0; rw [ZMod.val_zero, zero_nsmul] }

private lemma card_mulAut_elemAbelian_le {Q₀ : Type*} [Group Q₀] {r k : ℕ}
    (hr : r.Prime) (hk : 1 ≤ k) (hcomm : ∀ a b : Q₀, a * b = b * a)
    (hexp : ∀ q : Q₀, q ^ r = 1) (hcardQ : Nat.card Q₀ = r ^ (2 * k)) :
    Nat.card (MulAut Q₀) ≤ r ^ (4 * k * k) := by
  classical
  let _ : CommGroup Q₀ := { (inferInstance : Group Q₀) with mul_comm := hcomm }
  let _ : Fact r.Prime := ⟨hr⟩
  let _ : Module (ZMod r) (Additive Q₀) := elemAbelianZModModule Q₀ r hr.one_lt hexp
  have hcardQ_ne : Nat.card Q₀ ≠ 0 := by rw [hcardQ]; exact pow_ne_zero _ hr.ne_zero
  let _ : Finite Q₀ := Nat.finite_of_card_ne_zero hcardQ_ne
  let _ : Finite (Additive Q₀) := inferInstance
  let _ : Fintype (Additive Q₀) := Fintype.ofFinite _
  have hrankQ : Module.finrank (ZMod r) (Additive Q₀) = 2 * k := by
    have h1 := FiniteField.pow_finrank_eq_natCard r (Additive Q₀)
    rw [show Nat.card (Additive Q₀) = Nat.card Q₀ from rfl, hcardQ] at h1
    exact Nat.pow_right_injective hr.one_lt h1
  let ιAut : MulAut Q₀ → GLV (ZMod r) (Additive Q₀) := fun α =>
    ⟨({ toFun := fun q => Additive.ofMul (α (Additive.toMul q))
        invFun := fun q => Additive.ofMul (α.symm (Additive.toMul q))
        left_inv := fun q => by simp
        right_inv := fun q => by simp
        map_add' := fun q₁ q₂ => map_mul α (Additive.toMul q₁) (Additive.toMul q₂)
        map_smul' := fun a q => by
          change Additive.ofMul (α ((Additive.toMul q) ^ a.val)) =
            a.val • Additive.ofMul (α (Additive.toMul q))
          rw [map_pow]
          rfl } : Additive Q₀ ≃ₗ[ZMod r] Additive Q₀).toEquiv, ⟨_, rfl⟩⟩
  have hinj : Function.Injective ιAut := by
    intro α β h
    ext q
    exact congrFun (congrArg Equiv.toFun (congrArg Subtype.val h)) (Additive.ofMul q)
  have hle := Nat.card_le_card_of_injective ιAut hinj
  have hgl := (card_GLV_lt_pow (K := ZMod r) (V := Additive Q₀) (by rw [hrankQ]; omega)).le
  rw [ZMod.card, hrankQ, show (2 * k) * (2 * k) = 4 * k * k by ring] at hgl
  exact hle.trans hgl

private lemma card_hom_elemAbelian_unitRoots_le {Q₀ K ι : Type*} [Group Q₀] [Field K] [Fintype K]
    {r k : ℕ} (hr : r.Prime) (hcomm : ∀ a b : Q₀, a * b = b * a)
    (hexp : ∀ q : Q₀, q ^ r = 1) (hcardQ : Nat.card Q₀ = r ^ (2 * k))
    (s : ι → (Q₀ →* unitRootsSubgroup K r)) (hs : Function.Injective s) :
    Nat.card ι ≤ r ^ (2 * k) := by
  classical
  let _ : CommGroup Q₀ := { (inferInstance : Group Q₀) with mul_comm := hcomm }
  let _ : Fact r.Prime := ⟨hr⟩
  let _ : Module (ZMod r) (Additive Q₀) := elemAbelianZModModule Q₀ r hr.one_lt hexp
  have hcardQ_ne : Nat.card Q₀ ≠ 0 := by rw [hcardQ]; exact pow_ne_zero _ hr.ne_zero
  let _ : Finite Q₀ := Nat.finite_of_card_ne_zero hcardQ_ne
  let _ : Finite (Additive Q₀) := inferInstance
  let _ : Fintype (Additive Q₀) := Fintype.ofFinite _
  have hrankQ : Module.finrank (ZMod r) (Additive Q₀) = 2 * k := by
    have h1 := FiniteField.pow_finrank_eq_natCard r (Additive Q₀)
    rw [show Nat.card (Additive Q₀) = Nat.card Q₀ from rfl, hcardQ] at h1
    exact Nat.pow_right_injective hr.one_lt h1
  let b := Module.Basis.ofVectorSpace (ZMod r) (Additive Q₀)
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex (ZMod r) (Additive Q₀)) := Fintype.ofFinite _
  have hbcard : Fintype.card (Module.Basis.ofVectorSpaceIndex (ZMod r) (Additive Q₀)) = 2 * k := by
    rw [← Module.finrank_eq_card_basis b, hrankQ]
  let ev : (Q₀ →* unitRootsSubgroup K r) →
      (Module.Basis.ofVectorSpaceIndex (ZMod r) (Additive Q₀) → unitRootsSubgroup K r) :=
    fun f i => f (Additive.toMul (b i))
  have hinj : Function.Injective ev := by
    intro f₁ f₂ h
    apply DFunLike.ext
    intro q
    have hrep : (Additive.ofMul q) =
        ∑ i : Module.Basis.ofVectorSpaceIndex (ZMod r) (Additive Q₀),
          (b.equivFun (Additive.ofMul q) i) • b i :=
      (b.sum_equivFun (Additive.ofMul q)).symm
    suffices hforall : ∀ s : Finset (Module.Basis.ofVectorSpaceIndex (ZMod r) (Additive Q₀)),
        ∀ coeff : Module.Basis.ofVectorSpaceIndex (ZMod r) (Additive Q₀) → ZMod r,
          f₁ (Additive.toMul (∑ i ∈ s, coeff i • b i)) =
            f₂ (Additive.toMul (∑ i ∈ s, coeff i • b i)) by
      have := hforall Finset.univ (b.equivFun (Additive.ofMul q))
      rwa [← hrep] at this
    intro s coeff
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, toMul_add, map_mul, map_mul, ih]
      congr 1
      change f₁ ((Additive.toMul (b i)) ^ (coeff i).val) =
        f₂ ((Additive.toMul (b i)) ^ (coeff i).val)
      rw [map_pow, map_pow]
      exact congrArg (fun u : unitRootsSubgroup K r => u ^ (coeff i).val) (congrFun h i)
  have hle := Nat.card_le_card_of_injective (ev ∘ s) (hinj.comp hs)
  rw [Nat.card_fun,
    Nat.card_eq_fintype_card (α := Module.Basis.ofVectorSpaceIndex (ZMod r) (Additive Q₀)),
    hbcard] at hle
  exact hle.trans (Nat.pow_le_pow_left (card_unitRootsSubgroup_le K r hr.pos) _)

/-- Order bound for Aschbacher class `C₆` over `GaloisField p f`:
`|G₀| ≤ f * (p^f - 1) * r^{4k^2 + 2k}` and `|proj(G₀)| ≤ f * r^{4k^2 + 2k}`. -/
theorem card_le_of_isAschbacherC6 {p f d : ℕ} [Fact p.Prime] (hf : 1 ≤ f)
    {G₀ : Subgroup (Perm (Fin d → GaloisField p f))}
    (hG₀ : G₀ ≤ GammaL (GaloisField p f) (Fin d → GaloisField p f))
    (hC6 : IsAschbacherC6 p (K := GaloisField p f) d G₀) :
    ∃ r k : ℕ, r.Prime ∧ r ≠ p ∧ 1 ≤ k ∧ d = r ^ k ∧
      Nat.card G₀ ≤ f * (p ^ f - 1) * r ^ (4 * k * k + 2 * k) ∧
      (∀ hd : 1 ≤ d,
        let _ : Nontrivial (Fin d → GaloisField p f) :=
          ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, hd⟩)⟩⟩
        Nat.card ((G₀.subgroupOf (GammaL (GaloisField p f) (Fin d → GaloisField p f))).map
          (projHom (GaloisField p f) (Fin d → GaloisField p f))) ≤ f * r ^ (4 * k * k + 2 * k)) := by
  classical
  let K := GaloisField p f
  let V := Fin d → K
  obtain ⟨r, k, hr, hrp, hk, hdr, R, hR_GL, hnorm, hcent, hZnorm, hab, hcardQ, hexp⟩ := hC6
  have hdn_top : 1 ≤ d := by rw [hdr]; exact one_le_pow₀ hr.pos
  have hdn2 : 2 ≤ d := by
    rw [hdr]
    calc 2 ≤ r := hr.two_le
      _ = r ^ 1 := (pow_one r).symm
      _ ≤ r ^ k := Nat.pow_le_pow_right hr.pos hk
  let _ : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, hdn_top⟩)⟩⟩
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Finite (K ≃+* K) := Finite.of_injective _ DFunLike.coe_injective
  let Z := ((scalarHom K V).range.map (GammaL K V).subtype).subgroupOf R
  let _ : Z.Normal := hZnorm
  let G₀' := G₀.subgroupOf (GammaL K V)
  let G₁ := G₀ ⊓ GLV K V
  have hcard_G₀ : Nat.card G₀ ≤ f * Nat.card G₁ := by
    let ψ : G₀' →* (K ≃+* K) := (gammaSigma K V).comp G₀'.subtype
    have hcard0 : Nat.card G₀ = Nat.card G₀' :=
      Nat.card_congr (Equiv.ofBijective (fun x => ⟨⟨x.1, hG₀ x.2⟩, x.2⟩)
        ⟨fun _ _ h => Subtype.ext (congrArg (fun z : G₀' => ((z.1 : GammaL K V) : Perm V)) h),
         fun y => ⟨⟨y.1.1, y.2⟩, rfl⟩⟩)
    have hkm := Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv] at hkm
    have hrange : Nat.card ψ.range ≤ f := by
      have hle := Nat.card_le_card_of_injective ψ.range.subtype ψ.range.subtype_injective
      rwa [card_ringAut_galoisField p (by omega : f ≠ 0)] at hle
    have hker : Nat.card ψ.ker = Nat.card G₁ := by
      refine Nat.card_congr (Equiv.ofBijective
        (fun x => ⟨x.1.1.1, x.1.2, (mem_ker_gammaSigma x.1.1).1 x.2⟩) ⟨?_, ?_⟩)
      · intro a b h
        exact Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : G₁ => z.1) h)))
      · rintro ⟨g, hg0, hgGL⟩
        have hgΓ := GLV_le_GammaL K V hgGL
        exact ⟨⟨⟨⟨g, hgΓ⟩, hg0⟩, (mem_ker_gammaSigma ⟨g, hgΓ⟩).2 hgGL⟩, rfl⟩
    rw [hcard0, hkm, hker]
    exact Nat.mul_le_mul_right _ hrange
  have hscalars_comm : ∀ g ∈ GLV K V, ∀ c : Kˣ, g * (scalarHom K V c : Perm V) =
      (scalarHom K V c : Perm V) * g := by
    intro g hg c
    obtain ⟨L, rfl⟩ := hg
    refine Equiv.ext fun x => ?_
    change L ((c : K) • x) = (c : K) • L x
    exact L.map_smul (c : K) x
  have hsc_inj : Function.Injective (scalarHom K V) := by
    intro a b h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hv' : (a : K) • v = (b : K) • v :=
      congrFun (congrArg (fun z : GammaL K V => ((z : Perm V) : V → V)) h) v
    have hsub : ((a : K) - (b : K)) • v = 0 := by rw [sub_smul, hv', sub_self]
    exact Units.ext (sub_eq_zero.1 ((smul_eq_zero.1 hsub).resolve_right hv))
  have hnorm_G₁ : ∀ g : G₁, ∀ x : R, g.1 * x.1 * g.1⁻¹ ∈ R := fun g x => hnorm g.1 g.2.1 x.1 x.2
  have hfix_Z : ∀ g : G₁, ∀ z : Z, g.1 * (z.1 : Perm V) * g.1⁻¹ = z.1 := by
    intro g z
    obtain ⟨sc, ⟨c, rfl⟩, hsc⟩ := z.2
    have hcomm := hscalars_comm g.1 g.2.2 c
    have hc_eq : (z.1 : Perm V) = (scalarHom K V c : Perm V) := hsc.symm
    rw [hc_eq, hcomm, mul_inv_cancel_right]
  let conjAut (g : G₁) : MulAut (R ⧸ Z) :=
    let conjR (u : G₁) : R →* R :=
      { toFun := fun x => ⟨u.1 * x.1 * u.1⁻¹, hnorm_G₁ u x⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun x y => Subtype.ext (by
          change u.1 * (x.1 * y.1) * u.1⁻¹ = (u.1 * x.1 * u.1⁻¹) * (u.1 * y.1 * u.1⁻¹)
          group) }
    let f := (QuotientGroup.mk' Z).comp (conjR g)
    let f_inv := (QuotientGroup.mk' Z).comp (conjR g⁻¹)
    have hfZ : ∀ u : G₁, Z ≤ ((QuotientGroup.mk' Z).comp (conjR u)).ker := fun u z hz => by
      rw [MonoidHom.mem_ker]
      change QuotientGroup.mk (⟨u.1 * z.1 * u.1⁻¹, hnorm_G₁ u z⟩ : R) = 1
      have h1 : (⟨u.1 * z.1 * u.1⁻¹, hnorm_G₁ u z⟩ : R) = z := Subtype.ext (hfix_Z u ⟨z, hz⟩)
      rw [h1, QuotientGroup.eq_one_iff]
      exact hz
    { toEquiv :=
        { toFun := QuotientGroup.lift Z f (hfZ g)
          invFun := QuotientGroup.lift Z f_inv (hfZ g⁻¹)
          left_inv := fun q => Quotient.inductionOn q fun x => by
            apply congrArg QuotientGroup.mk; apply Subtype.ext
            change g⁻¹.1 * (g.1 * x.1 * g.1⁻¹) * g⁻¹.1⁻¹ = x.1
            have hg' : g⁻¹.1 = g.1⁻¹ := rfl
            rw [hg']; group
          right_inv := fun q => Quotient.inductionOn q fun x => by
            apply congrArg QuotientGroup.mk; apply Subtype.ext
            change g.1 * (g⁻¹.1 * x.1 * g⁻¹.1⁻¹) * g.1⁻¹ = x.1
            have hg' : g⁻¹.1 = g.1⁻¹ := rfl
            rw [hg']; group }
      map_mul' := (QuotientGroup.lift Z f (hfZ g)).map_mul }
  let conjQ : G₁ →* MulAut (R ⧸ Z) :=
    { toFun := conjAut
      map_one' := by
        ext q
        refine Quotient.inductionOn q fun x => ?_
        apply congrArg QuotientGroup.mk; apply Subtype.ext; simp
      map_mul' := fun g₁ g₂ => by
        ext q
        refine Quotient.inductionOn q fun x => ?_
        apply congrArg QuotientGroup.mk; apply Subtype.ext
        change (g₁.1 * g₂.1) * x.1 * (g₁.1 * g₂.1)⁻¹ =
          g₁.1 * (g₂.1 * x.1 * g₂.1⁻¹) * g₁.1⁻¹
        group }
  have hcard_MulAut : Nat.card (MulAut (R ⧸ Z)) ≤ r ^ (4 * k * k) :=
    card_mulAut_elemAbelian_le hr hk hab hexp hcardQ
  have hcard_ker_bound : ∀ hd : 1 ≤ d,
      let _ : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, hd⟩)⟩⟩
      Nat.card (((conjQ.ker.map G₁.subtype).subgroupOf (GammaL K V)).map (projHom K V)) ≤
        r ^ (2 * k) := by
    intro hd _
    have hscal_uniq : ∀ (g : conjQ.ker) (x : R),
        ∃! u : unitRootsSubgroup K r,
          g.1.1 * x.1 * g.1.1⁻¹ * x.1⁻¹ = (scalarHom K V u.1 : Perm V) := by
      intro g x
      have hq : conjQ g.1 (QuotientGroup.mk x) = QuotientGroup.mk x := by
        have hg := g.2; rw [MonoidHom.mem_ker] at hg; simp [hg]
      have hz : ⟨g.1.1 * x.1 * g.1.1⁻¹ * x.1⁻¹,
          R.mul_mem (hnorm_G₁ g.1 x) (R.inv_mem x.2)⟩ ∈ Z := by
        have hmk : QuotientGroup.mk (⟨g.1.1 * x.1 * g.1.1⁻¹, hnorm_G₁ g.1 x⟩ : R) =
            QuotientGroup.mk x := hq
        have hqinv : (QuotientGroup.mk (x⁻¹ * ⟨g.1.1 * x.1 * g.1.1⁻¹, hnorm_G₁ g.1 x⟩) : R ⧸ Z) = 1 := by
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hmk, inv_mul_cancel]
        rw [QuotientGroup.eq_one_iff] at hqinv
        have hconj := hZnorm.conj_mem _ hqinv x
        convert hconj using 1; ext1; simp [mul_assoc]
      obtain ⟨sc, ⟨c, rfl⟩, hsc⟩ := hz
      have hpow_r : x.1 ^ r ∈ ((scalarHom K V).range.map (GammaL K V).subtype) := by
        have hqr : (QuotientGroup.mk x : R ⧸ Z) ^ r = 1 := hexp _
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hqr
        exact Subgroup.mem_subgroupOf.1 hqr
      have hcomm_xr : g.1.1 * (x.1 ^ r) * g.1.1⁻¹ = x.1 ^ r := by
        obtain ⟨scr, ⟨c_r, rfl⟩, hcr⟩ := hpow_r
        have hcr_eq : x.1 ^ r = (scalarHom K V c_r : Perm V) := hcr.symm
        rw [hcr_eq, hscalars_comm g.1.1 g.1.2.2 c_r, mul_inv_cancel_right]
      have hconj_x : g.1.1 * x.1 * g.1.1⁻¹ = (scalarHom K V c : Perm V) * x.1 := by
        have hc_eq : g.1.1 * x.1 * g.1.1⁻¹ * x.1⁻¹ = (scalarHom K V c : Perm V) := hsc.symm
        rw [← hc_eq, mul_assoc, inv_mul_cancel_right]
      have hperm : ∀ m : ℕ, g.1.1 * x.1 ^ m * g.1.1⁻¹ = (g.1.1 * x.1 * g.1.1⁻¹) ^ m := by
        intro m; induction m with
        | zero => simp
        | succ m ihm => rw [pow_succ, pow_succ, ← ihm]; group
      have hconj_xr : g.1.1 * (x.1 ^ r) * g.1.1⁻¹ =
          ((scalarHom K V c : Perm V) ^ r) * x.1 ^ r := by
        have hcm : Commute (scalarHom K V c : Perm V) x.1 :=
          (hscalars_comm x.1 (hR_GL x.2) c).symm
        rw [hperm r, hconj_x, hcm.mul_pow]
      have hcr1 : (c ^ r : Kˣ) = 1 := by
        have hpow_sc : (scalarHom K V (c ^ r) : Perm V) = ((scalarHom K V c : Perm V) ^ r) :=
          congrArg (fun g : GammaL K V => (g : Perm V)) (map_pow (scalarHom K V) c r)
        have hsc' : (scalarHom K V (c ^ r) : Perm V) = (scalarHom K V 1 : Perm V) := by
          have : ((scalarHom K V c : Perm V) ^ r) * x.1 ^ r = 1 * x.1 ^ r := by
            rw [← hconj_xr, hcomm_xr, one_mul]
          rw [hpow_sc, mul_right_cancel this, map_one]; rfl
        exact hsc_inj (Subtype.ext hsc')
      refine ⟨⟨c, hcr1⟩, hsc.symm, fun u hu => ?_⟩
      have hsc' : (scalarHom K V u.1 : Perm V) = (scalarHom K V c : Perm V) := by
        rw [← hu]; exact hsc.symm
      exact Subtype.ext (hsc_inj (Subtype.ext hsc'))
    let cocycle : conjQ.ker → (R ⧸ Z) →* unitRootsSubgroup K r := fun g =>
      let fR : R →* unitRootsSubgroup K r :=
        { toFun := fun x => (hscal_uniq g x).choose
          map_one' := ((hscal_uniq g 1).unique (hscal_uniq g 1).choose_spec.1 (by simp [map_one]))
          map_mul' := fun x y => by
            apply (hscal_uniq g (x * y)).unique (hscal_uniq g (x * y)).choose_spec.1
            set ux := (hscal_uniq g x).choose
            set uy := (hscal_uniq g y).choose
            have hx : g.1.1 * x.1 * g.1.1⁻¹ * x.1⁻¹ = (scalarHom K V ux.1 : Perm V) :=
              (hscal_uniq g x).choose_spec.1
            have hy : g.1.1 * y.1 * g.1.1⁻¹ * y.1⁻¹ = (scalarHom K V uy.1 : Perm V) :=
              (hscal_uniq g y).choose_spec.1
            have hconjx : g.1.1 * x.1 * g.1.1⁻¹ = (scalarHom K V ux.1 : Perm V) * x.1 := by
              rw [← hx, mul_assoc, inv_mul_cancel_right]
            have hconjy : g.1.1 * y.1 * g.1.1⁻¹ = (scalarHom K V uy.1 : Perm V) * y.1 := by
              rw [← hy, mul_assoc, inv_mul_cancel_right]
            have hcomm : Commute x.1 (scalarHom K V uy.1 : Perm V) :=
              hscalars_comm x.1 (hR_GL x.2) _
            calc g.1.1 * (x * y).1 * g.1.1⁻¹ * (x * y).1⁻¹
                = (g.1.1 * x.1 * g.1.1⁻¹) * (g.1.1 * y.1 * g.1.1⁻¹) * y.1⁻¹ * x.1⁻¹ := by
                  simp [mul_assoc]
              _ = (scalarHom K V ux.1 : Perm V) *
                    (x.1 * (scalarHom K V uy.1 : Perm V)) * y.1 * y.1⁻¹ * x.1⁻¹ := by
                  rw [hconjx, hconjy]; group
              _ = (scalarHom K V (ux * uy).1 : Perm V) := by
                  rw [hcomm.eq]; simp only [Subgroup.coe_mul, map_mul, mul_assoc]; group }
      QuotientGroup.lift Z fR (fun z hz => by
        rw [MonoidHom.mem_ker]
        apply (hscal_uniq g z).unique (hscal_uniq g z).choose_spec.1
        simp [hfix_Z g.1 ⟨z, hz⟩, map_one])
    let kerProj := ((conjQ.ker.map G₁.subtype).subgroupOf (GammaL K V)).map (projHom K V)
    have hmem : ∀ p : kerProj, ∃ g : conjQ.ker,
        projHom K V ⟨g.1.1, GLV_le_GammaL K V g.1.2.2⟩ = p.1 := by
      rintro ⟨p, ⟨⟨g, hgΓ⟩, ⟨g', hg', hgg⟩, rfl⟩⟩
      exact ⟨⟨g', hg'⟩, congrArg (projHom K V) (Subtype.ext hgg)⟩
    have hinj : Function.Injective (fun p : kerProj => cocycle (hmem p).choose) := by
      intro p₁ p₂ heq
      let g₁ := (hmem p₁).choose
      let g₂ := (hmem p₂).choose
      have hcommR : g₂.1.1⁻¹ * g₁.1.1 ∈ Subgroup.centralizer (R : Set (Perm V)) ⊓ GLV K V := by
        refine ⟨Subgroup.mem_centralizer_iff.2 fun x hx => ?_,
          (GLV K V).mul_mem ((GLV K V).inv_mem g₂.1.2.2) g₁.1.2.2⟩
        have hc1 := (hscal_uniq g₁ ⟨x, hx⟩).choose_spec.1
        have hc2 := (hscal_uniq g₂ ⟨x, hx⟩).choose_spec.1
        have hceq : (hscal_uniq g₁ ⟨x, hx⟩).choose = (hscal_uniq g₂ ⟨x, hx⟩).choose :=
          congrArg (fun f : (R ⧸ Z) →* unitRootsSubgroup K r => f (QuotientGroup.mk ⟨x, hx⟩)) heq
        rw [hceq, ← hc2] at hc1
        have heqc : g₁.1.1 * x * g₁.1.1⁻¹ = g₂.1.1 * x * g₂.1.1⁻¹ := mul_right_cancel hc1
        calc x * (g₂.1.1⁻¹ * g₁.1.1) = g₂.1.1⁻¹ * (g₂.1.1 * x * g₂.1.1⁻¹) * g₁.1.1 := by group
          _ = g₂.1.1⁻¹ * (g₁.1.1 * x * g₁.1.1⁻¹) * g₁.1.1 := by rw [← heqc]
          _ = (g₂.1.1⁻¹ * g₁.1.1) * x := by group
      rw [hcent] at hcommR
      obtain ⟨sc, ⟨c, rfl⟩, hc⟩ := hcommR
      have hp_eq : projHom K V ⟨g₁.1.1, GLV_le_GammaL K V g₁.1.2.2⟩ =
          projHom K V ⟨g₂.1.1, GLV_le_GammaL K V g₂.1.2.2⟩ := by
        have hdiff : ⟨g₂.1.1, GLV_le_GammaL K V g₂.1.2.2⟩⁻¹ *
            ⟨g₁.1.1, GLV_le_GammaL K V g₁.1.2.2⟩ = scalarHom K V c := Subtype.ext hc.symm
        have hpr := congrArg (projHom K V) hdiff
        rw [map_mul, map_inv, @projHom_scalarHom K V _ _ _ _ c, inv_mul_eq_one] at hpr
        exact hpr.symm
      exact Subtype.ext (by rw [← (hmem p₁).choose_spec, ← (hmem p₂).choose_spec, hp_eq])
    exact card_hom_elemAbelian_unitRoots_le (K := K) hr hab hexp hcardQ _ hinj
  have hcard_G₁_proj : ∀ hd : 1 ≤ d,
      let _ : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, hd⟩)⟩⟩
      Nat.card ((G₁.subgroupOf (GammaL K V)).map (projHom K V)) ≤ r ^ (4 * k * k + 2 * k) := by
    intro hd _
    let projG₁ := (G₁.subgroupOf (GammaL K V)).map (projHom K V)
    let π₁ : G₁ →* projG₁ :=
      { toFun := fun g => ⟨projHom K V ⟨g.1, GLV_le_GammaL K V g.2.2⟩,
          ⟨⟨g.1, GLV_le_GammaL K V g.2.2⟩, g.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun a b => Subtype.ext (by
          change projHom K V ⟨a.1 * b.1, _⟩ = projHom K V ⟨a.1, _⟩ * projHom K V ⟨b.1, _⟩
          rw [← map_mul]; rfl) }
    have hπ₁_surj : Function.Surjective π₁ := by
      rintro ⟨p, ⟨⟨g, hgΓ⟩, hg₁, rfl⟩⟩; exact ⟨⟨g, hg₁⟩, rfl⟩
    let K_proj := conjQ.ker.map π₁
    have hK_norm : K_proj.Normal := Subgroup.Normal.map inferInstance π₁ hπ₁_surj
    have hcard_split := Subgroup.card_eq_card_quotient_mul_card_subgroup K_proj
    have hq_le : Nat.card (projG₁ ⧸ K_proj) ≤ Nat.card conjQ.range := by
      let fQ : G₁ →* projG₁ ⧸ K_proj := (QuotientGroup.mk' K_proj).comp π₁
      have hfQ_ker : conjQ.ker ≤ fQ.ker := fun g hg => by
        rw [MonoidHom.mem_ker]
        change QuotientGroup.mk (π₁ g) = 1
        rw [QuotientGroup.eq_one_iff]; exact ⟨g, hg, rfl⟩
      let desc : conjQ.range →* projG₁ ⧸ K_proj :=
        (QuotientGroup.lift conjQ.ker fQ hfQ_ker).comp
          (QuotientGroup.quotientKerEquivRange conjQ).symm.toMonoidHom
      have hdesc_surj : Function.Surjective desc := fun q => by
        obtain ⟨p, rfl⟩ := QuotientGroup.mk'_surjective K_proj q
        obtain ⟨g, rfl⟩ := hπ₁_surj p
        refine ⟨⟨conjQ g, g, rfl⟩, ?_⟩
        change QuotientGroup.lift conjQ.ker fQ hfQ_ker
          ((QuotientGroup.quotientKerEquivRange conjQ).symm ⟨conjQ g, g, rfl⟩) = _
        have heq : (QuotientGroup.quotientKerEquivRange conjQ).symm ⟨conjQ g, g, rfl⟩ =
            QuotientGroup.mk g := by
          apply (QuotientGroup.quotientKerEquivRange conjQ).injective
          rw [MulEquiv.apply_symm_apply]; rfl
        rw [heq]; rfl
      exact Nat.card_le_card_of_surjective desc hdesc_surj
    have hK_le : Nat.card K_proj ≤ r ^ (2 * k) := by
      have hcard_eq : Nat.card K_proj =
          Nat.card (((conjQ.ker.map G₁.subtype).subgroupOf (GammaL K V)).map (projHom K V)) := by
        refine Nat.card_congr (Equiv.ofBijective
          (fun x => ⟨x.1.1, by
            obtain ⟨g, hg, hgx⟩ := x.2
            exact ⟨⟨g.1, GLV_le_GammaL K V g.2.2⟩, ⟨g, hg, rfl⟩,
              congrArg Subtype.val hgx⟩⟩) ⟨?_, ?_⟩)
        · intro a b h
          exact Subtype.ext (Subtype.ext (congrArg
            (fun y : (((conjQ.ker.map G₁.subtype).subgroupOf (GammaL K V)).map (projHom K V)) =>
              y.1) h))
        · rintro ⟨p, ⟨gΓ, ⟨g, hg, hgg⟩, rfl⟩⟩
          refine ⟨⟨⟨projHom K V gΓ, ⟨gΓ, Subgroup.mem_subgroupOf.2
            ((show ((gΓ : GammaL K V) : Perm V) = g.1 from hgg.symm) ▸ g.2),
            rfl⟩⟩, ⟨g, hg, ?_⟩⟩, rfl⟩
          exact Subtype.ext (congrArg (projHom K V) (Subtype.ext hgg))
      rw [hcard_eq]
      exact hcard_ker_bound hd
    rw [hcard_split, pow_add]
    exact Nat.mul_le_mul (hq_le.trans
      ((Nat.card_le_card_of_injective conjQ.range.subtype conjQ.range.subtype_injective).trans
        hcard_MulAut)) hK_le
  have hdn2_rank : 2 ≤ Module.finrank K V := by rw [Module.finrank_fin_fun]; exact hdn2
  have hG₁_GammaL : G₁ ≤ GammaL K V := inf_le_right.trans (GLV_le_GammaL K V)
  refine ⟨r, k, hr, hrp, hk, hdr, ?_, ?_⟩
  · have hG₁_bound := card_subgroup_GammaL_le_mul_proj (K := K) (V := V) hdn2_rank hG₁_GammaL
    rw [Fintype.card_eq_nat_card, GaloisField.card p f (by omega)] at hG₁_bound
    have h1 := hG₁_bound.trans (Nat.mul_le_mul_left _ (hcard_G₁_proj hdn_top))
    have h2 := hcard_G₀.trans (Nat.mul_le_mul_left f h1)
    rwa [← mul_assoc] at h2
  · intro hd _
    let S₀ : Subgroup (Perm V) := G₀ ⊓ (scalarHom K V).range.map (GammaL K V).subtype
    let S₁ : Subgroup (Perm V) := G₁ ⊓ (scalarHom K V).range.map (GammaL K V).subtype
    have hsc_pos : 0 < Nat.card S₁ := Nat.card_pos
    have hmul_eq := card_subgroup_GammaL_eq (K := K) (V := V) hdn2_rank hG₀
    have hmul_eq₁ := card_subgroup_GammaL_eq (K := K) (V := V) hdn2_rank hG₁_GammaL
    have hsc_eq : S₀ = S₁ := by
      ext g
      constructor
      · rintro ⟨hg0, sc, ⟨c, rfl⟩, hsc⟩
        refine ⟨⟨hg0, ⟨LinearEquiv.smulOfUnit c, Equiv.ext fun v => ?_⟩⟩,
          scalarHom K V c, ⟨c, rfl⟩, hsc⟩
        change (linearToPerm K V (LinearEquiv.smulOfUnit c)) v = g v
        rw [← hsc]; rfl
      · rintro ⟨hg1, hsc⟩; exact ⟨hg1.1, hsc⟩
    have hle_mul :
        Nat.card S₁ * Nat.card (G₀'.map (projHom K V)) ≤
        Nat.card S₁ * (f * Nat.card ((G₁.subgroupOf (GammaL K V)).map (projHom K V))) := by
      calc Nat.card S₁ * Nat.card (G₀'.map (projHom K V))
          = Nat.card G₀ := by rw [← hsc_eq, hmul_eq]
        _ ≤ f * Nat.card G₁ := hcard_G₀
        _ = Nat.card S₁ * (f * Nat.card ((G₁.subgroupOf (GammaL K V)).map (projHom K V))) := by
          rw [hmul_eq₁]; ring
    exact (Nat.le_of_mul_le_mul_left hle_mul hsc_pos).trans
      (Nat.mul_le_mul_left f (hcard_G₁_proj hd))

/-- Order bound for Aschbacher class `C₇` over `GaloisField p f`:
`|G₀| ≤ f * t! * (p^f)^{t * a₀^2}` (strictly `< f * t! * (p^f)^{t * a₀^2}` since `|GL_{a₀}| < q^{a₀^2}`). -/
theorem card_le_of_isAschbacherC7 {p f d : ℕ} [Fact p.Prime] (hf : 1 ≤ f)
    {G₀ : Subgroup (Perm (Fin d → GaloisField p f))}
    (hG₀ : G₀ ≤ GammaL (GaloisField p f) (Fin d → GaloisField p f))
    (hC7 : IsAschbacherC7 (K := GaloisField p f) d G₀) :
    ∃ t a₀ : ℕ, 2 ≤ t ∧ 2 ≤ a₀ ∧ a₀ ^ t = d ∧
      Nat.card G₀ < f * t.factorial * (p ^ f) ^ (t * (a₀ * a₀)) := by
  classical
  let K := GaloisField p f
  let V := Fin d → K
  obtain ⟨t, a₀, ht, ha₀, hda, ι, hact⟩ := hC7
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Finite (K ≃+* K) := Finite.of_injective _ DFunLike.coe_injective
  have hcardK : Fintype.card K = p ^ f :=
    Fintype.card_eq_nat_card.trans (GaloisField.card p f (by omega))
  let L_of (σ : K ≃+* K) (gf : Perm (Fin a₀ → K))
      (hadd : ∀ x y, gf (x + y) = gf x + gf y)
      (hsmul : ∀ (c : K) x, gf (c • x) = σ c • gf x) : GLV K (Fin a₀ → K) :=
    let e : (Fin a₀ → K) ≃ₗ[K] (Fin a₀ → K) :=
      { toFun := fun x i => σ.symm (gf x i)
        invFun := fun y i => (gf.symm (fun j => σ (y j))) i
        left_inv := fun x => by
          ext i
          dsimp only
          have hgf : (fun j => σ (σ.symm (gf x j))) = gf x :=
            funext fun j => σ.apply_symm_apply _
          rw [hgf]
          exact congrFun (gf.symm_apply_apply x) i
        right_inv := fun y => by
          ext i
          dsimp only
          have hgf : gf (gf.symm (fun j => σ (y j))) = fun j => σ (y j) :=
            gf.apply_symm_apply _
          rw [hgf]
          exact σ.symm_apply_apply (y i)
        map_add' := fun x y => by
          ext i
          change σ.symm ((gf (x + y)) i) = σ.symm ((gf x) i) + σ.symm ((gf y) i)
          rw [hadd, Pi.add_apply, map_add]
        map_smul' := fun c x => by
          ext i
          change σ.symm ((gf (c • x)) i) = c * σ.symm ((gf x) i)
          rw [hsmul, Pi.smul_apply, smul_eq_mul, map_mul, RingEquiv.symm_apply_apply] }
    ⟨e.toEquiv, ⟨e, rfl⟩⟩
  let φ : G₀ → (K ≃+* K) × Perm (Fin t) × (Fin t → GLV K (Fin a₀ → K)) := fun g =>
    let h := hact g.1 g.2
    let σ := h.choose
    let τ := h.choose_spec.choose
    let gf := h.choose_spec.choose_spec.choose
    let hspec := h.choose_spec.choose_spec.choose_spec
    (σ, τ, fun j => L_of σ (gf j) (hspec.1 j) (hspec.2.1 j))
  have hinj : Function.Injective φ := by
    intro g₁ g₂ heq
    set h₁ := hact g₁.1 g₁.2
    set h₂ := hact g₂.1 g₂.2
    set σ₁ := h₁.choose
    set σ₂ := h₂.choose
    set τ₁ := h₁.choose_spec.choose
    set τ₂ := h₂.choose_spec.choose
    set gf₁ := h₁.choose_spec.choose_spec.choose
    set gf₂ := h₂.choose_spec.choose_spec.choose
    have hσ : σ₁ = σ₂ := congrArg Prod.fst heq
    have hτ : τ₁ = τ₂ := congrArg (fun p => p.2.1) heq
    have hL : ∀ j,
        L_of σ₁ (gf₁ j) (h₁.choose_spec.choose_spec.choose_spec.1 j)
          (h₁.choose_spec.choose_spec.choose_spec.2.1 j) =
        L_of σ₂ (gf₂ j) (h₂.choose_spec.choose_spec.choose_spec.1 j)
          (h₂.choose_spec.choose_spec.choose_spec.2.1 j) :=
      congrFun (congrArg (fun p => p.2.2) heq)
    have hgf : ∀ j, gf₁ j = gf₂ j := fun j => by
      ext x i
      have hxi : σ₁.symm (gf₁ j x i) = σ₂.symm (gf₂ j x i) :=
        congrFun (congrArg (fun l : GLV K (Fin a₀ → K) => l.1 x) (hL j)) i
      have hxi' : σ₁ (σ₁.symm (gf₁ j x i)) = σ₁ (σ₂.symm (gf₂ j x i)) := congrArg σ₁ hxi
      rw [σ₁.apply_symm_apply] at hxi'
      rw [hσ, σ₂.apply_symm_apply] at hxi'
      exact hxi'
    have htprod : ∀ v : Fin t → (Fin a₀ → K),
        ι (g₁.1 (ι.symm (PiTensorProduct.tprod K v))) =
          ι (g₂.1 (ι.symm (PiTensorProduct.tprod K v))) := fun v => by
      have ha1 : ι (g₁.1 (ι.symm (PiTensorProduct.tprod K v))) =
          PiTensorProduct.tprod K (fun j => gf₁ (τ₁⁻¹ j) (v (τ₁⁻¹ j))) :=
        h₁.choose_spec.choose_spec.choose_spec.2.2 v
      have ha2 : ι (g₂.1 (ι.symm (PiTensorProduct.tprod K v))) =
          PiTensorProduct.tprod K (fun j => gf₂ (τ₂⁻¹ j) (v (τ₂⁻¹ j))) :=
        h₂.choose_spec.choose_spec.choose_spec.2.2 v
      rw [ha1, ha2]
      congr 1; funext j; rw [hτ, hgf]
    have hadd1 : ∀ x y : V, g₁.1 (x + y) = g₁.1 x + g₁.1 y := by
      obtain ⟨_, hadd1, -⟩ := hG₀ g₁.2; exact hadd1
    have hadd2 : ∀ x y : V, g₂.1 (x + y) = g₂.1 x + g₂.1 y := by
      obtain ⟨_, hadd2, -⟩ := hG₀ g₂.2; exact hadd2
    have hall : ∀ z : PiTensorProduct K (fun _ : Fin t => (Fin a₀ → K)),
        ι (g₁.1 (ι.symm z)) = ι (g₂.1 (ι.symm z)) := by
      intro z
      refine PiTensorProduct.induction_on z ?_ ?_
      · intro r v
        have hsm : r • PiTensorProduct.tprod K v =
            PiTensorProduct.tprod K (Function.update v ⟨0, by omega⟩ (r • v ⟨0, by omega⟩)) := by
          have h := ((PiTensorProduct.tprod K).map_update_smul v ⟨0, by omega⟩ r (v ⟨0, by omega⟩)).symm
          rwa [Function.update_eq_self] at h
        rw [hsm]
        exact htprod _
      · intro x y hx hy
        simp only [LinearEquiv.map_add, hadd1, hadd2, hx, hy]
    apply Subtype.ext
    ext v i
    have hz := congrFun (ι.injective (hall (ι v))) i
    simpa using hz
  let _ : Finite (Perm (Fin t) × (Fin t → GLV K (Fin a₀ → K))) := inferInstance
  let _ : Finite ((K ≃+* K) × Perm (Fin t) × (Fin t → GLV K (Fin a₀ → K))) :=
    inferInstance
  have hle := Nat.card_le_card_of_injective φ hinj
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_perm,
    Nat.card_eq_fintype_card (α := Fin t), Fintype.card_fin,
    card_ringAut_galoisField p (by omega : f ≠ 0)] at hle
  have hgl := card_GLV_lt_pow (K := K) (V := Fin a₀ → K)
    (by rw [Module.finrank_fin_fun]; omega)
  rw [Module.finrank_fin_fun, hcardK] at hgl
  have hpow : Nat.card (GLV K (Fin a₀ → K)) ^ t < ((p ^ f) ^ (a₀ * a₀)) ^ t :=
    Nat.pow_lt_pow_left hgl (by omega)
  have hf_pos : 0 < f * t.factorial := Nat.mul_pos (by omega) (Nat.factorial_pos t)
  have hmul := Nat.mul_lt_mul_of_pos_left hpow hf_pos
  rw [← pow_mul, mul_comm (a₀ * a₀) t] at hmul
  exact ⟨t, a₀, ht, ha₀, hda, lt_of_le_of_lt (by simpa [mul_assoc] using hle) hmul⟩

end FieldAndAschbacherBounds

/-! ## Section 2b: Perfection of Classical / Alternating Groups and `A_c` Normalizer -/

section PerfectionAndAlt

private lemma subgroup_commutator_self_le {G : Type*} [Group G] (H : Subgroup G) :
    ⁅H, H⁆ ≤ H :=
  Subgroup.commutator_le.2 fun _ ha _ hb =>
    H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)) (H.inv_mem hb)

/-- For `3 ≤ d`, `SL_d(K)` is perfect: `[SL_d(K), SL_d(K)] = SL_d(K)`. -/
theorem commutator_SLV_eq_self (K : Type*) [Field K] {d : ℕ} (hd : 3 ≤ d) :
    ⁅SLV K (Fin d → K), SLV K (Fin d → K)⁆ = SLV K (Fin d → K) := by
  refine le_antisymm (subgroup_commutator_self_le _) ?_
  conv_lhs => rw [SLV_eq_closure_elemTransvections (K := K) (d := d) (by omega)]
  rw [Subgroup.closure_le]
  rintro g ⟨i, j, hij, t, rfl⟩
  have hk_exists : ∃ k : Fin d, k ≠ i ∧ k ≠ j := by
    have hlt : ({i, j} : Finset (Fin d)).card < Fintype.card (Fin d) := by
      have h1 : ({i, j} : Finset (Fin d)).card ≤ 2 := Finset.card_le_two
      rw [Fintype.card_fin]; omega
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact ⟨k, hk.1, hk.2⟩
  obtain ⟨k, hki, hkj⟩ := hk_exists
  have hik : i ≠ k := hki.symm
  have hmem : ∀ {a b : Fin d} (hab : a ≠ b) (s : K), elemTransv K d hab s ∈ SLV K (Fin d → K) :=
    fun {a b} hab s =>
      (SLV_eq_closure_elemTransvections (K := K) (d := d) (by omega)).symm ▸
        Subgroup.subset_closure ⟨a, b, hab, s, rfl⟩
  have hinv_eq : ∀ {a b : Fin d} (hab : a ≠ b) (s : K),
      (elemTransv K d hab s)⁻¹ = elemTransv K d hab (-s) := fun {a b} hab s => by
    refine inv_eq_of_mul_eq_one_right (Equiv.ext fun x => funext fun m => ?_)
    change elemTransv K d hab s (elemTransv K d hab (-s) x) m = x m
    rw [elemTransv_apply_coord, elemTransv_apply_coord, elemTransv_apply_coord]
    by_cases hm : m = a
    · subst hm; simp only [↓reduceIte, hab.symm]; ring
    · simp only [hm, ↓reduceIte]
  have hcomm_eq : ⁅elemTransv K d hik t, elemTransv K d hkj 1⁆ = elemTransv K d hij t := by
    change elemTransv K d hik t * elemTransv K d hkj 1 *
      (elemTransv K d hik t)⁻¹ * (elemTransv K d hkj 1)⁻¹ = elemTransv K d hij t
    rw [hinv_eq hik t, hinv_eq hkj 1]
    refine Equiv.ext fun x => funext fun m => ?_
    simp only [Perm.mul_apply, elemTransv_apply_coord, hki.symm, hkj.symm, hij.symm, ↓reduceIte]
    by_cases hmi : m = i
    · subst hmi; simp only [↓reduceIte, hki, hik, hij]; ring
    · by_cases hmk : m = k
      · subst hmk; simp only [↓reduceIte, hmi, hkj]; ring
      · simp only [hmi, hmk, ↓reduceIte]
  rw [← hcomm_eq]
  exact Subgroup.commutator_mem_commutator (hmem hik t) (hmem hkj 1)

private def sympTransv {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (hBa : B.IsAlt) (v : V) (c : K) : Perm V where
  toFun x := x + (c * B v x) • v
  invFun x := x + (-c * B v x) • v
  left_inv x := by
    dsimp only
    have hvv : B v v = 0 := hBa v
    have hB : B v (x + (c * B v x) • v) = B v x := by simp [map_add, hvv]
    rw [hB, add_assoc, ← add_smul]
    simp
  right_inv x := by
    dsimp only
    have hvv : B v v = 0 := hBa v
    have hB : B v (x + (-c * B v x) • v) = B v x := by simp [map_add, hvv]
    rw [hB, add_assoc, ← add_smul]
    simp

private lemma bilin_alt_skew {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : LinearMap.BilinForm K V} (hBa : B.IsAlt) (x y : V) : B x y = - B y x := by
  have h := hBa (x + y)
  simp only [map_add, LinearMap.add_apply, hBa x, hBa y, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma sympTransv_mem_Sp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (hBa : B.IsAlt) (v : V) (c : K) :
    sympTransv B hBa v c ∈ Sp K V B := by
  let L : V ≃ₗ[K] V :=
    { toEquiv := sympTransv B hBa v c
      map_add' := fun x y => by
        change (x + y) + (c * B v (x + y)) • v = (x + (c * B v x) • v) + (y + (c * B v y) • v)
        simp only [map_add, mul_add, add_smul]; abel
      map_smul' := fun a x => by
        change a • x + (c * B v (a • x)) • v = a • (x + (c * B v x) • v)
        simp only [map_smul, smul_eq_mul, smul_add, smul_smul]; ring_nf }
  refine ⟨L, fun x y => ?_, rfl⟩
  change B (x + (c * B v x) • v) (y + (c * B v y) • v) = B x y
  simp only [map_add, LinearMap.add_apply, LinearMap.BilinForm.smul_left,
    LinearMap.BilinForm.smul_right, hBa v, mul_zero, add_zero]
  rw [bilin_alt_skew hBa x v]
  ring

private lemma sympTransv_closure_transitive {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (hBa : B.IsAlt) (hBn : B.Nondegenerate)
    (_hd2 : 2 ≤ Module.finrank K V) :
    ∀ u v : V, u ≠ 0 → v ≠ 0 →
      ∃ g ∈ Subgroup.closure
        {g : Perm V | ∃ (w : V) (c : K), ∀ x, g x = x + (c * B w x) • w},
        g u = v := by
  let T_B := Subgroup.closure
    {g : Perm V | ∃ (w : V) (c : K), ∀ x, g x = x + (c * B w x) • w}
  have hmem : ∀ (w : V) (c : K), sympTransv B hBa w c ∈ T_B := fun w c =>
    Subgroup.subset_closure ⟨w, c, fun _ => rfl⟩
  have hBne : ∀ u v : V, B u v ≠ 0 → ∃ g ∈ T_B, g u = v := fun u v huv => by
    refine ⟨sympTransv B hBa (u - v) (-(B u v)⁻¹), hmem _ _, ?_⟩
    change u + (-(B u v)⁻¹ * B (u - v) u) • (u - v) = v
    have hBu : B (u - v) u = B u v := by
      simp only [map_sub, LinearMap.sub_apply, hBa u, zero_sub]
      exact (bilin_alt_skew hBa u v).symm
    rw [hBu, neg_mul, inv_mul_cancel₀ huv, neg_one_smul]
    abel
  intro u v hu hv
  by_cases huv : B u v ≠ 0
  · exact hBne u v huv
  · push Not at huv
    by_cases hker : ∀ x, B u x = 0 ↔ B v x = 0
    · have hne0 : ∃ f₀ : V, B u f₀ ≠ 0 := by
        by_contra h0; push Not at h0
        exact hu (hBn.1 u h0)
      obtain ⟨f₀, hf₀⟩ := hne0
      let w := (B u f₀)⁻¹ • f₀
      have hBw : B u w = 1 := by
        simp only [w, LinearMap.BilinForm.smul_right, inv_mul_cancel₀ hf₀]
      have hBvw : B v w ≠ 0 := fun hz => by
        have := (hker w).2 hz
        rw [hBw] at this; exact one_ne_zero this
      have hBuw : B u (u + w) ≠ 0 := by
        rw [map_add, hBa u, zero_add, hBw]; exact one_ne_zero
      have hBwv : B (u + w) v ≠ 0 := by
        rw [map_add, LinearMap.add_apply, huv, zero_add]
        exact fun hz => hBvw (by rw [bilin_alt_skew hBa v w, hz, neg_zero])
      obtain ⟨g₁, hg₁, h1⟩ := hBne u (u + w) hBuw
      obtain ⟨g₂, hg₂, h2⟩ := hBne (u + w) v hBwv
      exact ⟨g₂ * g₁, T_B.mul_mem hg₂ hg₁, by simp [Perm.mul_apply, h1, h2]⟩
    · have hw_ex : ∃ w : V, B u w ≠ 0 ∧ B v w ≠ 0 := by
        by_cases h1 : ∃ w₁, B u w₁ ≠ 0 ∧ B v w₁ = 0
        · obtain ⟨w₁, hw₁u, hw₁v⟩ := h1
          have h2 : ∃ w₂, B v w₂ ≠ 0 := by
            by_contra h0; push Not at h0; exact hv (hBn.1 v h0)
          obtain ⟨w₂, hw₂v⟩ := h2
          by_cases hw₂u : B u w₂ = 0
          · exact ⟨w₁ + w₂, by simp [map_add, hw₁u, hw₂u],
              by simp [map_add, hw₁v, hw₂v]⟩
          · exact ⟨w₂, hw₂u, hw₂v⟩
        · have h1' : ∃ w₁, B u w₁ = 0 ∧ B v w₁ ≠ 0 := by
            by_contra h0; push Not at h0 h1
            apply hker; intro x
            exact ⟨fun hux => h0 x hux, fun hvx => by_contra fun hux => h1 x hux hvx⟩
          obtain ⟨w₁, hw₁u, hw₁v⟩ := h1'
          have h2 : ∃ w₂, B u w₂ ≠ 0 := by
            by_contra h0; push Not at h0; exact hu (hBn.1 u h0)
          obtain ⟨w₂, hw₂u⟩ := h2
          by_cases hw₂v : B v w₂ = 0
          · exact ⟨w₁ + w₂, by simp [map_add, hw₁u, hw₂u],
              by simp [map_add, hw₁v, hw₂v]⟩
          · exact ⟨w₂, hw₂u, hw₂v⟩
      obtain ⟨w, hwu, hwv⟩ := hw_ex
      have hwu' : B u w ≠ 0 := hwu
      have hwv' : B w v ≠ 0 := fun hz => hwv (by rw [bilin_alt_skew hBa v w, hz, neg_zero])
      obtain ⟨g₁, hg₁, h1⟩ := hBne u w hwu'
      obtain ⟨g₂, hg₂, h2⟩ := hBne w v hwv'
      exact ⟨g₂ * g₁, T_B.mul_mem hg₂ hg₁, by simp [Perm.mul_apply, h1, h2]⟩

private lemma Sp_eq_closure_aux {K : Type*} [Field K] (n : ℕ) :
    ∀ {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      Module.finrank K V ≤ n →
      ∀ (B : LinearMap.BilinForm K V), B.IsAlt → B.Nondegenerate →
      Sp K V B ≤ Subgroup.closure
        {g : Perm V | ∃ (v : V) (c : K), ∀ x, g x = x + (c * B v x) • v} := by
  induction n with
  | zero =>
    intro V _ _ _ hn B _ _ g _
    let _ : Subsingleton V := Module.finrank_zero_iff.1 (Nat.le_zero.1 hn)
    have hg1 : g = 1 := Equiv.ext fun x => Subsingleton.elim _ _
    rw [hg1]
    exact Subgroup.one_mem _
  | succ n ih =>
    intro V _ _ _ hn B hBa hBn g hg
    by_cases hsub : Subsingleton V
    · have hg1 : g = 1 := Equiv.ext fun x => Subsingleton.elim _ _
      rw [hg1]
      exact Subgroup.one_mem _
    · rw [not_subsingleton_iff_nontrivial] at hsub
      obtain ⟨e, he0⟩ := exists_ne (0 : V)
      have hf0 : ∃ f₀ : V, B e f₀ ≠ 0 := by
        by_contra h0; push Not at h0; exact he0 (hBn.1 e h0)
      obtain ⟨f₀, hf₀⟩ := hf0
      let f : V := (B e f₀)⁻¹ • f₀
      have hBef : B e f = 1 := by
        simp only [f, LinearMap.BilinForm.smul_right, inv_mul_cancel₀ hf₀]
      have hBfe : B f e = -1 := by rw [bilin_alt_skew hBa f e, hBef]
      have hd2 : 2 ≤ Module.finrank K V := by
        have hli : LinearIndependent K ![e, f] := by
          rw [Fintype.linearIndependent_iff]
          intro c hc i
          have hsum : c 0 • e + c 1 • f = 0 := by
            simpa [Fin.sum_univ_two] using hc
          have h0 : B e (c 0 • e + c 1 • f) = 0 := by rw [hsum, map_zero]
          have h1 : B f (c 0 • e + c 1 • f) = 0 := by rw [hsum, map_zero]
          simp only [map_add, LinearMap.BilinForm.smul_right, hBa e, hBa f, hBef, hBfe,
            mul_zero, zero_add, add_zero, mul_one, mul_neg] at h0 h1
          fin_cases i
          · exact neg_eq_zero.1 h1
          · exact h0
        simpa [Fintype.card_fin] using hli.fintype_card_le_finrank
      let T_B := Subgroup.closure
        {g : Perm V | ∃ (v : V) (c : K), ∀ x, g x = x + (c * B v x) • v}
      have hT_sub : T_B ≤ Sp K V B := (Subgroup.closure_le (Sp K V B)).2 (by
        rintro g ⟨v, c, hg⟩
        have hge : g = sympTransv B hBa v c := Equiv.ext hg
        rw [hge]
        exact sympTransv_mem_Sp B hBa v c)
      have hmem : ∀ (v : V) (c : K), sympTransv B hBa v c ∈ T_B := fun v c =>
        Subgroup.subset_closure ⟨v, c, fun _ => rfl⟩
      have hSp_pres : ∀ h ∈ Sp K V B, ∀ x y : V, B (h x) (h y) = B x y := by
        rintro h ⟨L, hL, rfl⟩ x y
        exact hL x y
      -- Step 1: move `g e` to `e`
      have hge0 : g e ≠ 0 := fun hz => he0 (g.injective (hz.trans (by
        obtain ⟨L, _, rfl⟩ := hg; exact L.map_zero.symm)))
      obtain ⟨t₁, ht₁, h1⟩ := sympTransv_closure_transitive B hBa hBn hd2 (g e) e hge0 he0
      let g₁ := t₁ * g
      have hg₁ : g₁ ∈ Sp K V B := (Sp K V B).mul_mem (hT_sub ht₁) hg
      have hg₁e : g₁ e = e := by simp [g₁, Perm.mul_apply, h1]
      -- Step 2: move `g₁ f` to `f` fixing `e`
      let f' := g₁ f
      have hBef' : B e f' = 1 := by
        calc B e (g₁ f) = B (g₁ e) (g₁ f) := by rw [hg₁e]
          _ = B e f := hSp_pres g₁ hg₁ e f
          _ = 1 := hBef
      have hBf'e : B f' e = -1 := by rw [bilin_alt_skew hBa f' e, hBef']
      have ht₂_ex : ∃ t₂ ∈ T_B, t₂ e = e ∧ t₂ f' = f := by
        by_cases hff' : B f' f = 0
        · refine ⟨sympTransv B hBa (f' + e - f) (-1) * sympTransv B hBa e 1,
            T_B.mul_mem (hmem _ _) (hmem _ _), ?_, ?_⟩
          · rw [Perm.mul_apply]
            have he1 : sympTransv B hBa e 1 e = e := by
              change e + (1 * B e e) • e = e; simp [hBa e]
            rw [he1]
            change e + (-1 * B (f' + e - f) e) • (f' + e - f) = e
            have hBe : B (f' + e - f) e = 0 := by
              simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
                hBf'e, hBa e, hBfe]; ring
            rw [hBe]; simp
          · rw [Perm.mul_apply]
            have hf1 : sympTransv B hBa e 1 f' = f' + e := by
              change f' + (1 * B e f') • e = f' + e
              rw [hBef', mul_one, one_smul]
            rw [hf1]
            change (f' + e) + (-1 * B (f' + e - f) (f' + e)) • (f' + e - f) = f
            have hBf1 : B (f' + e - f) (f' + e) = 1 := by
              have h1' : B f f' = 0 := by rw [bilin_alt_skew hBa f f', hff', neg_zero]
              simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
                hBa f', hBf'e, hBef', hBa e, h1', hBfe]; ring
            rw [hBf1, mul_one, neg_one_smul]; abel
        · refine ⟨sympTransv B hBa (f' - f) (-(B f' f)⁻¹), hmem _ _, ?_, ?_⟩
          · change e + (-(B f' f)⁻¹ * B (f' - f) e) • (f' - f) = e
            have hBe : B (f' - f) e = 0 := by
              simp only [map_sub, LinearMap.sub_apply, hBf'e, hBfe, sub_self]
            rw [hBe]; simp
          · change f' + (-(B f' f)⁻¹ * B (f' - f) f') • (f' - f) = f
            have hBf : B (f' - f) f' = B f' f := by
              have h1' : B f f' = -B f' f := bilin_alt_skew hBa f f'
              simp only [map_sub, LinearMap.sub_apply, hBa f', h1', zero_sub, neg_neg]
            rw [hBf, neg_mul, inv_mul_cancel₀ hff', neg_one_smul]; abel
      obtain ⟨t₂, ht₂, ht₂e, ht₂f⟩ := ht₂_ex
      let g₂ := t₂ * g₁
      have hg₂ : g₂ ∈ Sp K V B := (Sp K V B).mul_mem (hT_sub ht₂) hg₁
      have hg₂e : g₂ e = e := by simp [g₂, Perm.mul_apply, hg₁e, ht₂e]
      have hg₂f : g₂ f = f := by simp [g₂, Perm.mul_apply, f', ht₂f]
      -- Step 3: restrict `g₂` to `H⊥ = {w | B e w = 0 ∧ B f w = 0}`
      let Hperp : Submodule K V :=
        { carrier := {w | B e w = 0 ∧ B f w = 0}
          zero_mem' := ⟨map_zero _, map_zero _⟩
          add_mem' := fun ha hb => ⟨by simp [map_add, ha.1, hb.1], by simp [map_add, ha.2, hb.2]⟩
          smul_mem' := fun c x hx => ⟨by simp [map_smul, hx.1], by simp [map_smul, hx.2]⟩ }
      have hsplit : ∀ x : V,
          x - ((- B f x) • e + (B e x) • f) ∈ Hperp := fun x => by
        constructor
        · simp only [map_sub, map_add, LinearMap.BilinForm.smul_right, hBa e, hBef]
          ring
        · simp only [map_sub, map_add, LinearMap.BilinForm.smul_right, hBfe, hBa f]
          ring
      let φ_split : V ≃ₗ[K] (K × K) × Hperp :=
        { toFun := fun x => ((- B f x, B e x), ⟨x - ((- B f x) • e + (B e x) • f), hsplit x⟩)
          invFun := fun p => p.1.1 • e + p.1.2 • f + p.2.1
          left_inv := fun x => by simp
          right_inv := fun ⟨⟨a, b⟩, ⟨w, hwe, hwf⟩⟩ => by
            ext
            · simp [map_add, hBfe, hBa f, hwf]
            · simp [map_add, hBa e, hBef, hwe]
            · simp [map_add, hBfe, hBa f, hBa e, hBef, hwe, hwf]
          map_add' := fun x y => by
            ext <;> simp [map_add, add_smul] <;> abel
          map_smul' := fun c x => by
            ext <;> simp [smul_smul, smul_add, smul_sub] <;> abel }
      have hrank_perp : Module.finrank K Hperp ≤ n := by
        have hfin := φ_split.finrank_eq
        rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at hfin
        omega
      let B_perp : LinearMap.BilinForm K Hperp := B.comp Hperp.subtype Hperp.subtype
      have hBa_perp : B_perp.IsAlt := fun w => hBa w.1
      have hBn_perp : B_perp.Nondegenerate :=
        ⟨fun w hw => Subtype.ext (hBn.1 w.1 fun x => by
            have hx := φ_split.left_inv x
            rw [← hx]
            simp only [φ_split, LinearEquiv.coe_mk, map_add, LinearMap.BilinForm.smul_right]
            have hwe : B w.1 e = 0 := by rw [bilin_alt_skew hBa w.1 e, w.2.1, neg_zero]
            have hwf : B w.1 f = 0 := by rw [bilin_alt_skew hBa w.1 f, w.2.2, neg_zero]
            have hww' : B w.1 (x - ((-B f x) • e + (B e x) • f)) = 0 := hw ⟨_, hsplit x⟩
            rw [hwe, hwf, hww']; ring),
          fun w hw => Subtype.ext (hBn.1 w.1 fun x => by
            have hleft : ∀ u : Hperp, B_perp w u = 0 := fun u => by
              change B w.1 u.1 = 0
              rw [bilin_alt_skew hBa w.1 u.1]
              have hwu : B_perp u w = 0 := hw u
              change B u.1 w.1 = 0 at hwu
              rw [hwu, neg_zero]
            have hx := φ_split.left_inv x
            rw [← hx]
            simp only [φ_split, LinearEquiv.coe_mk, map_add, LinearMap.BilinForm.smul_right]
            have hwe : B w.1 e = 0 := by rw [bilin_alt_skew hBa w.1 e, w.2.1, neg_zero]
            have hwf : B w.1 f = 0 := by rw [bilin_alt_skew hBa w.1 f, w.2.2, neg_zero]
            have hww' : B w.1 (x - ((-B f x) • e + (B e x) • f)) = 0 := hleft ⟨_, hsplit x⟩
            rw [hwe, hwf, hww']; ring)⟩
      have hg₂_perp_mem : ∀ w ∈ Hperp, g₂ w ∈ Hperp := fun w hw =>
        ⟨by rw [← hg₂e, hSp_pres g₂ hg₂, hw.1], by rw [← hg₂f, hSp_pres g₂ hg₂, hw.2]⟩
      have hg₂_inv : g₂⁻¹ ∈ Sp K V B := (Sp K V B).inv_mem hg₂
      have hg₂_inv_perp_mem : ∀ w ∈ Hperp, g₂⁻¹ w ∈ Hperp := fun w hw =>
        ⟨by calc B e (g₂⁻¹ w) = B (g₂⁻¹ (g₂ e)) (g₂⁻¹ w) := by simp
              _ = B (g₂ e) w := hSp_pres g₂⁻¹ hg₂_inv (g₂ e) w
              _ = B e w := by rw [hg₂e]
              _ = 0 := hw.1,
         by calc B f (g₂⁻¹ w) = B (g₂⁻¹ (g₂ f)) (g₂⁻¹ w) := by simp
              _ = B (g₂ f) w := hSp_pres g₂⁻¹ hg₂_inv (g₂ f) w
              _ = B f w := by rw [hg₂f]
              _ = 0 := hw.2⟩
      obtain ⟨L₂, hL₂_iso, hL₂_eq⟩ := hg₂
      let L_perp : Hperp ≃ₗ[K] Hperp :=
        { toFun := fun w => ⟨g₂ w.1, hg₂_perp_mem w.1 w.2⟩
          invFun := fun w => ⟨g₂⁻¹ w.1, hg₂_inv_perp_mem w.1 w.2⟩
          left_inv := fun w => Subtype.ext (by simp)
          right_inv := fun w => Subtype.ext (by simp)
          map_add' := fun u v => Subtype.ext (by
            change g₂ (u.1 + v.1) = g₂ u.1 + g₂ v.1
            rw [← hL₂_eq]; exact L₂.map_add u.1 v.1)
          map_smul' := fun c w => Subtype.ext (by
            change g₂ (c • w.1) = c • g₂ w.1
            rw [← hL₂_eq]; exact L₂.map_smul c w.1) }
      have hg_perp : L_perp.toEquiv ∈ Sp K Hperp B_perp :=
        ⟨L_perp, fun u v => by
          change B (g₂ u.1) (g₂ v.1) = B u.1 v.1
          rw [← hL₂_eq]
          exact hL₂_iso u.1 v.1, rfl⟩
      have h_perp_mem := ih hrank_perp B_perp hBa_perp hBn_perp hg_perp
      have h_lift : ∀ p : Perm Hperp,
          p ∈ Subgroup.closure
            {g : Perm Hperp | ∃ (v : Hperp) (c : K), ∀ x, g x = x + (c * B_perp v x) • v} →
          ∃ h ∈ T_B, h e = e ∧ h f = f ∧ ∀ w : Hperp, h w.1 = (p w).1 := by
        intro p hp
        induction hp using Subgroup.closure_induction with
        | mem q hq =>
          obtain ⟨v, c, hq⟩ := hq
          refine ⟨sympTransv B hBa v.1 c, hmem v.1 c, ?_, ?_, fun w => ?_⟩
          · change e + (c * B v.1 e) • v.1 = e
            have hve : B v.1 e = 0 := by rw [bilin_alt_skew hBa v.1 e, v.2.1, neg_zero]
            rw [hve]; simp
          · change f + (c * B v.1 f) • v.1 = f
            have hvf : B v.1 f = 0 := by rw [bilin_alt_skew hBa v.1 f, v.2.2, neg_zero]
            rw [hvf]; simp
          · exact (congrArg Subtype.val (hq w)).symm
        | one => exact ⟨1, T_B.one_mem, rfl, rfl, fun _ => rfl⟩
        | mul p₁ p₂ _ _ ih₁ ih₂ =>
          obtain ⟨h₁, hh₁, he₁, hf₁, hw₁⟩ := ih₁
          obtain ⟨h₂, hh₂, he₂, hf₂, hw₂⟩ := ih₂
          refine ⟨h₁ * h₂, T_B.mul_mem hh₁ hh₂, by simp [Perm.mul_apply, he₁, he₂],
            by simp [Perm.mul_apply, hf₁, hf₂], fun w => by
              rw [Perm.mul_apply, Perm.mul_apply, hw₂, hw₁ (p₂ w)]⟩
        | inv p₁ _ ih₁ =>
          obtain ⟨h₁, hh₁, he₁, hf₁, hw₁⟩ := ih₁
          refine ⟨h₁⁻¹, T_B.inv_mem hh₁, h₁.injective (by simp [he₁]),
            h₁.injective (by simp [hf₁]), fun w => h₁.injective (by
              have hinv_cancel : h₁ (h₁⁻¹ w.1) = w.1 := h₁.apply_symm_apply w.1
              rw [hinv_cancel, hw₁ (p₁⁻¹ w)]
              simp)⟩
      obtain ⟨h_eq, hh_eq, hhe, hhf, hhw⟩ := h_lift _ h_perp_mem
      have hg₂_eq_h : g₂ = h_eq := Equiv.ext fun x => by
        have hx := φ_split.left_inv x
        let wx : Hperp := ⟨x - ((- B f x) • e + (B e x) • f), hsplit x⟩
        have hx_decomp : x = (-B f x) • e + (B e x) • f + wx.1 := hx.symm
        have hh_add_smul : ∃ Lh : V ≃ₗ[K] V, h_eq = Lh.toEquiv := by
          obtain ⟨Lh, -, hLh⟩ := hT_sub hh_eq
          exact ⟨Lh, hLh.symm⟩
        obtain ⟨Lh, hLh⟩ := hh_add_smul
        have he_L : Lh e = e := by change Lh.toEquiv e = e; rw [← hLh]; exact hhe
        have hf_L : Lh f = f := by change Lh.toEquiv f = f; rw [← hLh]; exact hhf
        have h_on_x : h_eq x = (-B f x) • e + (B e x) • f + h_eq wx.1 := by
          conv_lhs => rw [hx_decomp]
          rw [hLh]
          change Lh (((-B f x) • e + (B e x) • f) + wx.1) =
            (-B f x) • e + (B e x) • f + Lh wx.1
          rw [Lh.map_add, Lh.map_add, Lh.map_smul, Lh.map_smul, he_L, hf_L]
        have g₂_on_x : g₂ x = (-B f x) • e + (B e x) • f + g₂ wx.1 := by
          conv_lhs => rw [hx_decomp]
          rw [← hL₂_eq]
          have he2 : L₂ e = e := by
            have := congrArg (fun p : Perm V => p e) hL₂_eq
            exact this.trans hg₂e
          have hf2 : L₂ f = f := by
            have := congrArg (fun p : Perm V => p f) hL₂_eq
            exact this.trans hg₂f
          change L₂ (((-B f x) • e + (B e x) • f) + wx.1) =
            (-B f x) • e + (B e x) • f + L₂ wx.1
          rw [L₂.map_add, L₂.map_add, L₂.map_smul, L₂.map_smul, he2, hf2]
        rw [g₂_on_x, h_on_x, hhw wx]
        rfl
      have hg_mem : g = (t₁⁻¹ * t₂⁻¹) * g₂ := by dsimp only [g₂, g₁]; group
      rw [hg_mem, hg₂_eq_h]
      exact T_B.mul_mem (T_B.mul_mem (T_B.inv_mem ht₁) (T_B.inv_mem ht₂)) hh_eq

/-- Genuine Lean proof of symplectic transvection generation without external hypotheses. -/
theorem Sp_eq_closure_symplecticTransvections_proved {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hBa : B.IsAlt) (hBn : B.Nondegenerate) :
    Sp K V B =
      Subgroup.closure {g : Perm V | ∃ (v : V) (c : K), ∀ x, g x = x + (c * B v x) • v} := by
  refine le_antisymm (Sp_eq_closure_aux (Module.finrank K V) le_rfl B hBa hBn) ?_
  rw [Subgroup.closure_le]
  rintro g ⟨v, c, hg⟩
  have heq : g = sympTransv B hBa v c := Equiv.ext hg
  rw [heq]
  exact sympTransv_mem_Sp B hBa v c

private def sympTwoTransv {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (hBa : B.IsAlt) {u w : V} (huw : B u w = 0) (c : K) : Perm V where
  toFun x := x + c • (B u x • w + B w x • u)
  invFun x := x + (-c) • (B u x • w + B w x • u)
  left_inv x := by
    dsimp only
    have hwu : B w u = 0 := by rw [bilin_alt_skew hBa w u, huw, neg_zero]
    have h1 : B u (x + c • (B u x • w + B w x • u)) = B u x := by simp [map_add, huw, hBa u]
    have h2 : B w (x + c • (B u x • w + B w x • u)) = B w x := by simp [map_add, hwu, hBa w]
    rw [h1, h2]; module
  right_inv x := by
    dsimp only
    have hwu : B w u = 0 := by rw [bilin_alt_skew hBa w u, huw, neg_zero]
    have h1 : B u (x + (-c) • (B u x • w + B w x • u)) = B u x := by simp [map_add, huw, hBa u]
    have h2 : B w (x + (-c) • (B u x • w + B w x • u)) = B w x := by simp [map_add, hwu, hBa w]
    rw [h1, h2]; module

private lemma sympTwoTransv_mem_Sp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (hBa : B.IsAlt) {u w : V} (huw : B u w = 0) (c : K) :
    sympTwoTransv B hBa huw c ∈ Sp K V B := by
  have hwu : B w u = 0 := by rw [bilin_alt_skew hBa w u, huw, neg_zero]
  let L : V ≃ₗ[K] V :=
    { toEquiv := sympTwoTransv B hBa huw c
      map_add' := fun x y => by
        change (x + y) + c • (B u (x + y) • w + B w (x + y) • u) =
          (x + c • (B u x • w + B w x • u)) + (y + c • (B u y • w + B w y • u))
        simp only [map_add, add_smul, smul_add]; abel
      map_smul' := fun a x => by
        change a • x + c • (B u (a • x) • w + B w (a • x) • u) =
          a • (x + c • (B u x • w + B w x • u))
        simp only [map_smul, smul_eq_mul, smul_add, smul_smul]; ring_nf }
  refine ⟨L, fun x y => ?_, rfl⟩
  change B (x + c • (B u x • w + B w x • u)) (y + c • (B u y • w + B w y • u)) = B x y
  simp only [map_add, LinearMap.add_apply, LinearMap.BilinForm.smul_left,
    LinearMap.BilinForm.smul_right, hBa u, hBa w, huw, hwu, mul_zero, add_zero]
  rw [bilin_alt_skew hBa x u, bilin_alt_skew hBa x w]
  ring

/-- For `6 ≤ dim V`, `Sp(V, B)` is perfect: `[Sp(V, B), Sp(V, B)] = Sp(V, B)`. -/
theorem commutator_Sp_eq_self {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (hd : 6 ≤ Module.finrank K V)
    (B : LinearMap.BilinForm K V) (hBa : B.IsAlt) (hBn : B.Nondegenerate) :
    ⁅Sp K V B, Sp K V B⁆ = Sp K V B := by
  refine le_antisymm (subgroup_commutator_self_le _) ?_
  conv_lhs => rw [Sp_eq_closure_symplecticTransvections_proved B hBa hBn]
  rw [Subgroup.closure_le]
  rintro g ⟨u, c, hg⟩
  have hg_eq : g = sympTransv B hBa u c := Equiv.ext hg
  rw [hg_eq]
  by_cases hu0 : u = 0
  · subst hu0
    have hid : sympTransv B hBa 0 c = 1 := Equiv.ext fun x => by simp [sympTransv]
    rw [hid]; exact Subgroup.one_mem _
  · by_cases hc0 : c = 0
    · subst hc0
      have hid : sympTransv B hBa u 0 = 1 := Equiv.ext fun x => by simp [sympTransv]
      rw [hid]; exact Subgroup.one_mem _
    · have hex_hyper : ∀ (W : Submodule K V), 2 ≤ Module.finrank K W →
          (∀ w : W, (∀ w' : W, B w.1 w'.1 = 0) → w = 0) →
          ∃ e f : W, e ≠ 0 ∧ B e.1 f.1 = 1 ∧
            ∃ W' : Submodule K V, W' ≤ W ∧ (∀ x : W', B e.1 x.1 = 0 ∧ B f.1 x.1 = 0) ∧
              Module.finrank K W = 2 + Module.finrank K W' ∧
              (∀ w : W', (∀ w' : W', B w.1 w'.1 = 0) → w = 0) := by
        intro W hW2 hWn
        have hnt : Nontrivial W := by rw [← Module.finrank_pos_iff (R := K)]; omega
        obtain ⟨e, he0⟩ := exists_ne (0 : W)
        have hf0 : ∃ f₀ : W, B e.1 f₀.1 ≠ 0 := by
          by_contra h0; push Not at h0; exact he0 (hWn e h0)
        obtain ⟨f₀, hf₀⟩ := hf0
        let f : W := (B e.1 f₀.1)⁻¹ • f₀
        have hBef : B e.1 f.1 = 1 := by
          change B e.1 ((B e.1 f₀.1)⁻¹ • f₀.1) = 1
          rw [LinearMap.BilinForm.smul_right, inv_mul_cancel₀ hf₀]
        have hBfe : B f.1 e.1 = -1 := by rw [bilin_alt_skew hBa f.1 e.1, hBef]
        let W' : Submodule K V :=
          { carrier := {x | x ∈ W ∧ B e.1 x = 0 ∧ B f.1 x = 0}
            zero_mem' := ⟨W.zero_mem, map_zero _, map_zero _⟩
            add_mem' := fun ha hb => ⟨W.add_mem ha.1 hb.1,
              by simp [map_add, ha.2.1, hb.2.1], by simp [map_add, ha.2.2, hb.2.2]⟩
            smul_mem' := fun a x hx => ⟨W.smul_mem a hx.1,
              by simp [map_smul, hx.2.1], by simp [map_smul, hx.2.2]⟩ }
        have hsplit : ∀ x : W,
            x.1 - ((- B f.1 x.1) • e.1 + (B e.1 x.1) • f.1) ∈ W' := fun x => by
          refine ⟨W.sub_mem x.2 (W.add_mem (W.smul_mem _ e.2) (W.smul_mem _ f.2)), ?_, ?_⟩
          · simp only [map_sub, map_add, LinearMap.BilinForm.smul_right, hBa e.1, hBef]; ring
          · simp only [map_sub, map_add, LinearMap.BilinForm.smul_right, hBfe, hBa f.1]; ring
        let φ : W ≃ₗ[K] (K × K) × W' :=
          { toFun := fun x =>
              ((- B f.1 x.1, B e.1 x.1), ⟨x.1 - ((- B f.1 x.1) • e.1 + (B e.1 x.1) • f.1), hsplit x⟩)
            invFun := fun p => ⟨p.1.1 • e.1 + p.1.2 • f.1 + p.2.1,
              W.add_mem (W.add_mem (W.smul_mem _ e.2) (W.smul_mem _ f.2)) p.2.2.1⟩
            left_inv := fun x => Subtype.ext (by simp)
            right_inv := fun ⟨⟨a, b⟩, ⟨w, hwW, hwe, hwf⟩⟩ => by
              ext
              · simp [map_add, hBfe, hBa f.1, hwf]
              · simp [map_add, hBa e.1, hBef, hwe]
              · simp [map_add, hBfe, hBa f.1, hBa e.1, hBef, hwe, hwf]
            map_add' := fun x y => by ext <;> simp [map_add, add_smul] <;> abel
            map_smul' := fun a x => by
              ext <;> simp [smul_smul, smul_add, smul_sub] <;> abel }
        refine ⟨e, f, he0, hBef, W', fun _ hx => hx.1, fun x => x.2.2, ?_, fun w hw => ?_⟩
        · have hfin := φ.finrank_eq
          rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at hfin
          exact hfin
        · refine Subtype.ext (congrArg (Subtype.val : W → V) (hWn ⟨w.1, w.2.1⟩ fun x => ?_))
          have hx' : x.1 = (- B f.1 x.1) • e.1 + (B e.1 x.1) • f.1 +
              (x.1 - ((- B f.1 x.1) • e.1 + (B e.1 x.1) • f.1)) := by abel
          rw [hx']
          simp only [map_add, LinearMap.BilinForm.smul_right]
          have hwe : B w.1 e.1 = 0 := by rw [bilin_alt_skew hBa w.1 e.1, w.2.2.1, neg_zero]
          have hwf : B w.1 f.1 = 0 := by rw [bilin_alt_skew hBa w.1 f.1, w.2.2.2, neg_zero]
          have hww' : B w.1 (x.1 - ((- B f.1 x.1) • e.1 + (B e.1 x.1) • f.1)) = 0 :=
            hw ⟨_, hsplit x⟩
          rw [hwe, hwf, hww']; ring
      let e₁ : V := u
      have hf₁ : ∃ f₀, B e₁ f₀ ≠ 0 := by by_contra h0; push Not at h0; exact hu0 (hBn.1 e₁ h0)
      obtain ⟨f₁₀, hf₁₀⟩ := hf₁
      let f₁ : V := (B e₁ f₁₀)⁻¹ • f₁₀
      have hBe₁f₁ : B e₁ f₁ = 1 := by
        simp only [f₁, LinearMap.BilinForm.smul_right, inv_mul_cancel₀ hf₁₀]
      have hBf₁e₁ : B f₁ e₁ = -1 := by rw [bilin_alt_skew hBa f₁ e₁, hBe₁f₁]
      let W₁ : Submodule K V :=
        { carrier := {x | B e₁ x = 0 ∧ B f₁ x = 0}
          zero_mem' := ⟨map_zero _, map_zero _⟩
          add_mem' := fun ha hb => ⟨by simp [map_add, ha.1, hb.1], by simp [map_add, ha.2, hb.2]⟩
          smul_mem' := fun a x hx => ⟨by simp [map_smul, hx.1], by simp [map_smul, hx.2]⟩ }
      have hsplit₁ : ∀ x : V, x - ((- B f₁ x) • e₁ + (B e₁ x) • f₁) ∈ W₁ := fun x => by
        constructor
        · simp only [map_sub, map_add, LinearMap.BilinForm.smul_right, hBa e₁, hBe₁f₁]; ring
        · simp only [map_sub, map_add, LinearMap.BilinForm.smul_right, hBf₁e₁, hBa f₁]; ring
      let φ₁ : V ≃ₗ[K] (K × K) × W₁ :=
        { toFun := fun x => ((- B f₁ x, B e₁ x), ⟨x - ((- B f₁ x) • e₁ + (B e₁ x) • f₁), hsplit₁ x⟩)
          invFun := fun p => p.1.1 • e₁ + p.1.2 • f₁ + p.2.1
          left_inv := fun x => by simp
          right_inv := fun ⟨⟨a, b⟩, ⟨w, hwe, hwf⟩⟩ => by
            ext
            · simp [map_add, hBf₁e₁, hBa f₁, hwf]
            · simp [map_add, hBa e₁, hBe₁f₁, hwe]
            · simp [map_add, hBf₁e₁, hBa f₁, hBa e₁, hBe₁f₁, hwe, hwf]
          map_add' := fun x y => by ext <;> simp [map_add, add_smul] <;> abel
          map_smul' := fun a x => by
            ext <;> simp [smul_smul, smul_add, smul_sub] <;> abel }
      have hW₁_dim : 4 ≤ Module.finrank K W₁ := by
        have h := φ₁.finrank_eq
        rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at h
        omega
      have hW₁_nd : ∀ w : W₁, (∀ w' : W₁, B w.1 w'.1 = 0) → w = 0 := fun w hw => Subtype.ext (hBn.1 w.1 fun x => by
        have hx : x = (- B f₁ x) • e₁ + (B e₁ x) • f₁ + (x - ((- B f₁ x) • e₁ + (B e₁ x) • f₁)) := by abel
        rw [hx]
        simp only [map_add, LinearMap.BilinForm.smul_right]
        have hwe : B w.1 e₁ = 0 := by rw [bilin_alt_skew hBa w.1 e₁, w.2.1, neg_zero]
        have hwf : B w.1 f₁ = 0 := by rw [bilin_alt_skew hBa w.1 f₁, w.2.2, neg_zero]
        have hww' := hw ⟨_, hsplit₁ x⟩
        rw [hwe, hwf, hww']; ring)
      obtain ⟨e₂, f₂, he₂0, hBe₂f₂, W₂, hW₂_le, hW₂_orth, hW₂_dim, hW₂_nd⟩ :=
        hex_hyper W₁ (by omega) hW₁_nd
      obtain ⟨e₃, f₃, he₃0, hBe₃f₃, _, _, _, _⟩ :=
        hex_hyper W₂ (by omega) hW₂_nd
      have he₃_W₁ : e₃.1 ∈ W₁ := hW₂_le e₃.2
      have hf₃_W₁ : f₃.1 ∈ W₁ := hW₂_le f₃.2
      have hBe₁e₂ : B e₁ e₂.1 = 0 := e₂.2.1
      have hBe₁e₃ : B e₁ e₃.1 = 0 := he₃_W₁.1
      have hBe₁f₃ : B e₁ f₃.1 = 0 := hf₃_W₁.1
      have hBe₃e₂ : B e₃.1 e₂.1 = 0 := by
        rw [bilin_alt_skew hBa _ _, (hW₂_orth e₃).1, neg_zero]
      have hBf₃e₂ : B f₃.1 e₂.1 = 0 := by
        rw [bilin_alt_skew hBa _ _, (hW₂_orth f₃).1, neg_zero]
      have hBf₃e₃ : B f₃.1 e₃.1 = -1 := by rw [bilin_alt_skew hBa _ _, hBe₃f₃]
      have hBe₂e₁ : B e₂.1 e₁ = 0 := by rw [bilin_alt_skew hBa _ _, hBe₁e₂, neg_zero]
      have hBe₃e₁ : B e₃.1 e₁ = 0 := by rw [bilin_alt_skew hBa _ _, hBe₁e₃, neg_zero]
      have hBf₃e₁ : B f₃.1 e₁ = 0 := by rw [bilin_alt_skew hBa _ _, hBe₁f₃, neg_zero]
      have hBe₂e₃ : B e₂.1 e₃.1 = 0 := (hW₂_orth e₃).1
      have hBe₂f₃ : B e₂.1 f₃.1 = 0 := (hW₂_orth f₃).1
      let E₁₂ := sympTwoTransv B hBa hBe₁e₂ c
      have hE₁₂_comm : E₁₂ ∈ ⁅Sp K V B, Sp K V B⁆ := by
        let A := sympTwoTransv B hBa hBe₁e₃ c
        let D := sympTwoTransv B hBa hBf₃e₂ 1
        have hAinv : A⁻¹ = sympTwoTransv B hBa hBe₁e₃ (-c) :=
          inv_eq_of_mul_eq_one_right (Equiv.ext fun x => by
            change (x + (-c) • (B e₁ x • e₃.1 + B e₃.1 x • e₁)) +
              c • (B e₁ (x + (-c) • (B e₁ x • e₃.1 + B e₃.1 x • e₁)) • e₃.1 +
                B e₃.1 (x + (-c) • (B e₁ x • e₃.1 + B e₃.1 x • e₁)) • e₁) = x
            simp only [map_add, LinearMap.add_apply, LinearMap.BilinForm.smul_right,
              hBa e₁, hBa e₃.1, hBe₁e₃, hBe₃e₁, mul_zero, add_zero]
            module)
        have hDinv : D⁻¹ = sympTwoTransv B hBa hBf₃e₂ (-1) :=
          inv_eq_of_mul_eq_one_right (Equiv.ext fun x => by
            dsimp only [D]
            rw [Perm.mul_apply]
            change (x + (-1 : K) • (B f₃.1 x • e₂.1 + B e₂.1 x • f₃.1)) +
              (1 : K) • (B f₃.1 (x + (-1 : K) • (B f₃.1 x • e₂.1 + B e₂.1 x • f₃.1)) • e₂.1 +
                B e₂.1 (x + (-1 : K) • (B f₃.1 x • e₂.1 + B e₂.1 x • f₃.1)) • f₃.1) = x
            simp only [map_add, LinearMap.BilinForm.smul_right,
              hBa f₃.1, hBa e₂.1, hBf₃e₂, hBe₂f₃, mul_zero, add_zero]
            module)
        have hcomm : ⁅A, D⁆ = E₁₂ := by
          change A * D * A⁻¹ * D⁻¹ = E₁₂
          rw [hAinv, hDinv]
          refine Equiv.ext fun x => ?_
          change A (D (sympTwoTransv B hBa hBe₁e₃ (-c) (sympTwoTransv B hBa hBf₃e₂ (-1) x))) =
            E₁₂ x
          let y₁ := x + (-1 : K) • (B f₃.1 x • e₂.1 + B e₂.1 x • f₃.1)
          have hy₁_e₁ : B e₁ y₁ = B e₁ x := by
            simp only [y₁, map_add, LinearMap.BilinForm.smul_right, hBe₁e₂, hBe₁f₃, mul_zero, add_zero]
          have hy₁_e₃ : B e₃.1 y₁ = B e₃.1 x - B e₂.1 x := by
            simp only [y₁, map_add, LinearMap.BilinForm.smul_right, hBe₃e₂, hBe₃f₃,
              mul_zero, zero_add, mul_one, neg_one_mul]; ring
          have hy₁_f₃ : B f₃.1 y₁ = B f₃.1 x := by
            simp only [y₁, map_add, LinearMap.BilinForm.smul_right, hBf₃e₂, hBa f₃.1, mul_zero, add_zero]
          have hy₁_e₂ : B e₂.1 y₁ = B e₂.1 x := by
            simp only [y₁, map_add, LinearMap.BilinForm.smul_right, hBa e₂.1, hBe₂f₃, mul_zero, add_zero]
          let y₂ := y₁ + (-c) • (B e₁ y₁ • e₃.1 + B e₃.1 y₁ • e₁)
          have hy₂_e₁ : B e₁ y₂ = B e₁ x := by
            simp only [y₂, map_add, LinearMap.BilinForm.smul_right, hBe₁e₃, hBa e₁, hy₁_e₁,
              mul_zero, add_zero]
          have hy₂_e₂ : B e₂.1 y₂ = B e₂.1 x := by
            simp only [y₂, map_add, LinearMap.BilinForm.smul_right, hBe₂e₃, hBe₂e₁, hy₁_e₂,
              mul_zero, add_zero]
          have hy₂_e₃ : B e₃.1 y₂ = B e₃.1 x - B e₂.1 x := by
            simp only [y₂, map_add, LinearMap.BilinForm.smul_right, hBa e₃.1, hBe₃e₁, hy₁_e₃,
              mul_zero, add_zero]
          have hy₂_f₃ : B f₃.1 y₂ = B f₃.1 x + c * B e₁ x := by
            simp only [y₂, map_add, LinearMap.BilinForm.smul_right, hBf₃e₃, hBf₃e₁, hy₁_f₃, hy₁_e₁]
            ring
          let y₃ := y₂ + (1 : K) • (B f₃.1 y₂ • e₂.1 + B e₂.1 y₂ • f₃.1)
          have hy₃_e₁ : B e₁ y₃ = B e₁ x := by
            simp only [y₃, map_add, LinearMap.BilinForm.smul_right, hBe₁e₂, hBe₁f₃, hy₂_e₁,
              mul_zero, add_zero]
          have hy₃_e₃ : B e₃.1 y₃ = B e₃.1 x := by
            simp only [y₃, map_add, LinearMap.BilinForm.smul_right, hBe₃e₂, hBe₃f₃, hy₂_e₃, hy₂_e₂]
            ring
          change y₃ + c • (B e₁ y₃ • e₃.1 + B e₃.1 y₃ • e₁) =
            x + c • (B e₁ x • e₂.1 + B e₂.1 x • e₁)
          rw [hy₃_e₁, hy₃_e₃]
          dsimp only [y₃]
          rw [hy₂_f₃, hy₂_e₂]
          dsimp only [y₂]
          rw [hy₁_e₁, hy₁_e₃]
          dsimp only [y₁]
          module
        rw [← hcomm]
        exact Subgroup.commutator_mem_commutator
          (sympTwoTransv_mem_Sp B hBa hBe₁e₃ c) (sympTwoTransv_mem_Sp B hBa hBf₃e₂ 1)
      have hprod : sympTransv B hBa (e₁ + e₂.1) c =
          E₁₂ * sympTransv B hBa e₁ c * sympTransv B hBa e₂.1 c := by
        refine Equiv.ext fun x => ?_
        simp only [Perm.mul_apply, sympTransv, E₁₂, sympTwoTransv, Equiv.coe_fn_mk]
        simp only [map_add, LinearMap.add_apply, LinearMap.BilinForm.smul_right,
          hBa e₁, hBa e₂.1, hBe₁e₂, hBe₂e₁]
        module
      have hSp_T_sub : Subgroup.closure
          {g : Perm V | ∃ (w : V) (c : K), ∀ x, g x = x + (c * B w x) • w} ≤ Sp K V B :=
        (Subgroup.closure_le (Sp K V B)).2 (by
          rintro z ⟨w, s, hz⟩
          have hze : z = sympTransv B hBa w s := Equiv.ext hz
          rw [hze]
          exact sympTransv_mem_Sp B hBa w s)
      have hmod_eq : ∀ v w : V, v ≠ 0 → w ≠ 0 →
          sympTransv B hBa w c * (sympTransv B hBa v c)⁻¹ ∈ ⁅Sp K V B, Sp K V B⁆ := by
        intro v w hv0 hw0
        have htrans := sympTransv_closure_transitive B hBa hBn (by omega) v w hv0 hw0
        obtain ⟨h, hhT, hhv⟩ := htrans
        have hhSp : h ∈ Sp K V B := hSp_T_sub hhT
        have hh_inv : ∀ y : V, h (h⁻¹ y) = y := fun y => h.apply_symm_apply y
        have hconj : sympTransv B hBa w c = h * sympTransv B hBa v c * h⁻¹ := by
          refine Equiv.ext fun x => ?_
          change x + (c * B w x) • w = h (h⁻¹ x + (c * B v (h⁻¹ x)) • v)
          obtain ⟨Lh, hLh_iso, hLh_eq⟩ := hhSp
          have hLh_val : ∀ z, Lh z = h z := fun z => by rw [← hLh_eq]; rfl
          have hLw : Lh v = w := (hLh_val v).trans hhv
          have hLadd : h (h⁻¹ x + (c * B v (h⁻¹ x)) • v) =
              x + (c * B v (h⁻¹ x)) • h v := by
            rw [← hLh_val (h⁻¹ x + (c * B v (h⁻¹ x)) • v), Lh.map_add, Lh.map_smul,
              hLh_val (h⁻¹ x), hLh_val v, hh_inv x]
          rw [hLadd, hhv]
          have hBh : B w x = B v (h⁻¹ x) := by
            calc B w x = B (Lh v) (Lh (h⁻¹ x)) := by rw [hLw, hLh_val (h⁻¹ x), hh_inv x]
              _ = B v (h⁻¹ x) := hLh_iso v (h⁻¹ x)
          rw [hBh]
        rw [hconj]
        exact Subgroup.commutator_mem_commutator hhSp (sympTransv_mem_Sp B hBa v c)
      have he₂0' : e₂.1 ≠ 0 := fun hz => he₂0 (Subtype.ext hz)
      have he₁₂0 : e₁ + e₂.1 ≠ 0 := fun hz => by
        have : B f₁ (e₁ + e₂.1) = 0 := by rw [hz, map_zero]
        have hf₁e₂ : B f₁ e₂.1 = 0 := e₂.2.2
        simp only [map_add, hBf₁e₁, hf₁e₂, add_zero] at this
        exact absurd this (by norm_num)
      have hm1 := hmod_eq e₁ (e₁ + e₂.1) hu0 he₁₂0
      have hm2 := hmod_eq e₁ e₂.1 hu0 he₂0'
      have hcomm_mem : sympTransv B hBa e₁ c ∈ ⁅Sp K V B, Sp K V B⁆ := by
        have hX : E₁₂⁻¹ * (sympTransv B hBa (e₁ + e₂.1) c * (sympTransv B hBa e₁ c)⁻¹) ∈
            ⁅Sp K V B, Sp K V B⁆ :=
          Subgroup.mul_mem _ (Subgroup.inv_mem _ hE₁₂_comm) hm1
        have hmem_prod : (E₁₂⁻¹ * (sympTransv B hBa (e₁ + e₂.1) c * (sympTransv B hBa e₁ c)⁻¹)) *
            (sympTransv B hBa e₂.1 c * (sympTransv B hBa e₁ c)⁻¹)⁻¹ ∈ ⁅Sp K V B, Sp K V B⁆ :=
          Subgroup.mul_mem _ hX (Subgroup.inv_mem _ hm2)
        have hid_eq : (E₁₂⁻¹ * (sympTransv B hBa (e₁ + e₂.1) c * (sympTransv B hBa e₁ c)⁻¹)) *
            (sympTransv B hBa e₂.1 c * (sympTransv B hBa e₁ c)⁻¹)⁻¹ = sympTransv B hBa e₁ c := by
          rw [hprod]; group
        rwa [hid_eq] at hmem_prod
      exact hcomm_mem

lemma hermitian_zero_left {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {σ : K ≃+* K} {B : V → V → K} (hB : IsHermitianForm σ B) (y : V) : B 0 y = 0 := by
  have := hermitian_smul_left hB 0 0 y; simpa using this

private lemma exists_trace_nonzero {K : Type*} [Field K] (σ : K ≃+* K)
    (hσ_inv : σ.symm = σ) (hσ_ne : σ ≠ RingEquiv.refl K) :
    ∃ a : K, σ a + a ≠ 0 := by
  by_cases h2 : (2 : K) = 0
  · have hx : ∃ x : K, σ x ≠ x := by
      by_contra h; push Not at h
      exact hσ_ne (RingEquiv.ext h)
    obtain ⟨x, hx⟩ := hx
    refine ⟨x, fun hz => hx ?_⟩
    have hneg : σ x = -x := eq_neg_of_add_eq_zero_left hz
    have hneg_id : -x = x := by
      have : x + x = 0 := by
        calc x + x = (2 : K) * x := by ring
          _ = 0 := by rw [h2, zero_mul]
      exact (eq_neg_of_add_eq_zero_left this).symm
    exact hneg.trans hneg_id
  · refine ⟨1, ?_⟩
    rw [map_one, one_add_one_eq_two]
    exact h2

private def uTwoTransv {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (σ : K ≃+* K) (_hσ_inv : σ.symm = σ) (B : V → V → K) (hB : IsHermitianForm σ B)
    {u w : V} (huu : B u u = 0) (hww : B w w = 0) (huw : B u w = 0) (lam : K) : Perm V where
  toFun x := x + (lam * B w x) • u - (σ lam * B u x) • w
  invFun x := x + (-lam * B w x) • u - (σ (-lam) * B u x) • w
  left_inv x := by
    dsimp only
    have hwu : B w u = 0 := by rw [hB.2.2.1 w u, huw, map_zero]
    have hneg : ∀ (z a : V), B z (-a) = -B z a := fun z a => by
      rw [← neg_one_smul K a, hB.2.1]; ring
    have hadd_sub : ∀ (z a b : V), B z (x + a - b) = B z x + B z a - B z b := fun z a b => by
      rw [sub_eq_add_neg, hB.1, hB.1, hneg]; ring
    have hBw : B w (x + (lam * B w x) • u - (σ lam * B u x) • w) = B w x := by
      rw [hadd_sub, hB.2.1, hB.2.1, hwu, hww]; ring
    have hBu : B u (x + (lam * B w x) • u - (σ lam * B u x) • w) = B u x := by
      rw [hadd_sub, hB.2.1, hB.2.1, huu, huw]; ring
    rw [hBw, hBu, map_neg]; module
  right_inv x := by
    dsimp only
    have hwu : B w u = 0 := by rw [hB.2.2.1 w u, huw, map_zero]
    have hneg : ∀ (z a : V), B z (-a) = -B z a := fun z a => by
      rw [← neg_one_smul K a, hB.2.1]; ring
    have hadd_sub : ∀ (z a b : V), B z (x + a - b) = B z x + B z a - B z b := fun z a b => by
      rw [sub_eq_add_neg, hB.1, hB.1, hneg]; ring
    have hBw : B w (x + (-lam * B w x) • u - (σ (-lam) * B u x) • w) = B w x := by
      rw [hadd_sub, hB.2.1, hB.2.1, hwu, hww]; ring
    have hBu : B u (x + (-lam * B w x) • u - (σ (-lam) * B u x) • w) = B u x := by
      rw [hadd_sub, hB.2.1, hB.2.1, huu, huw]; ring
    rw [hBw, hBu, map_neg]; module

private lemma uTwoTransv_mem_SUV {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (σ : K ≃+* K) (hσ_inv : σ.symm = σ) (B : V → V → K) (hB : IsHermitianForm σ B)
    {u w : V} (huu : B u u = 0) (hww : B w w = 0) (huw : B u w = 0) (lam : K) :
    uTwoTransv σ hσ_inv B hB huu hww huw lam ∈ SUV K V B := by
  have hwu : B w u = 0 := by rw [hB.2.2.1 w u, huw, map_zero]
  have hσσ : ∀ z : K, σ (σ z) = z := fun z => by
    conv_lhs => rw [← (RingEquiv.ext_iff.1 hσ_inv z)]
    exact σ.apply_symm_apply z
  let L : V ≃ₗ[K] V :=
    { toEquiv := uTwoTransv σ hσ_inv B hB huu hww huw lam
      map_add' := fun x y => by
        change (x + y) + (lam * B w (x + y)) • u - (σ lam * B u (x + y)) • w =
          (x + (lam * B w x) • u - (σ lam * B u x) • w) +
            (y + (lam * B w y) • u - (σ lam * B u y) • w)
        simp only [hB.1]; module
      map_smul' := fun c x => by
        change c • x + (lam * B w (c • x)) • u - (σ lam * B u (c • x)) • w =
          c • (x + (lam * B w x) • u - (σ lam * B u x) • w)
        simp only [hB.2.1]; module }
  refine ⟨⟨L, rfl, fun x y => ?_⟩, ?_⟩
  · change B (x + (lam * B w x) • u - (σ lam * B u x) • w)
      (y + (lam * B w y) • u - (σ lam * B u y) • w) = B x y
    have hsplit : ∀ p q : V, B (p - q) = fun z => B p z - B q z := fun p q => funext fun z => by
      rw [sub_eq_add_neg, hermitian_add_left hB, ← neg_one_smul K q, hermitian_smul_left hB]
      simp; ring
    have hleft := congrFun (hsplit (x + (lam * B w x) • u) ((σ lam * B u x) • w))
      (y + (lam * B w y) • u - (σ lam * B u y) • w)
    rw [hleft, hermitian_add_left hB]
    have hBr : ∀ z : V, B z (y + (lam * B w y) • u - (σ lam * B u y) • w) =
        B z y + (lam * B w y) * B z u - (σ lam * B u y) * B z w := fun z => by
      rw [sub_eq_add_neg, hB.1, hB.1, ← neg_one_smul K ((σ lam * B u y) • w),
        hB.2.1, hB.2.1, hB.2.1]; ring
    rw [hBr x, hBr ((lam * B w x) • u), hBr ((σ lam * B u x) • w)]
    simp only [hermitian_smul_left hB, huu, hww, huw, hwu, map_mul, hσσ lam]
    have hsw : σ (B w x) = B x w := (hB.2.2.1 x w).symm
    have hsu : σ (B u x) = B x u := (hB.2.2.1 x u).symm
    rw [hsw, hsu]; ring
  · let f₁ : Module.Dual K V :=
      { toFun := fun x => lam * B w x
        map_add' := fun x y => by simp [hB.1, mul_add]
        map_smul' := fun c x => by simp [hB.2.1]; ring }
    let f₂ : Module.Dual K V :=
      { toFun := fun x => -(σ lam * B u x)
        map_add' := fun x y => by simp [hB.1]; ring
        map_smul' := fun c x => by simp [hB.2.1]; ring }
    have hf₁_u : f₁ u = 0 := by simp [f₁, hwu]
    have hf₂_w : f₂ w = 0 := by simp [f₂, huw]
    let p₁ : Perm V :=
      { toFun := fun x => x + f₁ x • u
        invFun := fun x => x + (-f₁ x) • u
        left_inv := fun x => by
          dsimp only
          have h1 : f₁ (x + f₁ x • u) = f₁ x := by rw [map_add, map_smul, smul_eq_mul, hf₁_u, mul_zero, add_zero]
          rw [h1]; module
        right_inv := fun x => by
          dsimp only
          have h1 : f₁ (x + (-f₁ x) • u) = f₁ x := by rw [map_add, map_smul, smul_eq_mul, hf₁_u, mul_zero, add_zero]
          rw [h1]; module }
    let p₂ : Perm V :=
      { toFun := fun x => x + f₂ x • w
        invFun := fun x => x + (-f₂ x) • w
        left_inv := fun x => by
          dsimp only
          have h1 : f₂ (x + f₂ x • w) = f₂ x := by rw [map_add, map_smul, smul_eq_mul, hf₂_w, mul_zero, add_zero]
          rw [h1]; module
        right_inv := fun x => by
          dsimp only
          have h1 : f₂ (x + (-f₂ x) • w) = f₂ x := by rw [map_add, map_smul, smul_eq_mul, hf₂_w, mul_zero, add_zero]
          rw [h1]; module }
    have ht₁ : p₁ ∈ transvections K V := ⟨f₁, u, hf₁_u, fun _ => rfl⟩
    have ht₂ : p₂ ∈ transvections K V := ⟨f₂, w, hf₂_w, fun _ => rfl⟩
    have hprod : uTwoTransv σ hσ_inv B hB huu hww huw lam = p₂ * p₁ := by
      refine Equiv.ext fun x => ?_
      change x + (lam * B w x) • u - (σ lam * B u x) • w =
        (x + (lam * B w x) • u) + (-(σ lam * B u (x + (lam * B w x) • u))) • w
      simp only [hB.1, hB.2.1, huu]
      module
    rw [hprod]
    exact (SLV K V).mul_mem (transvections_subset_SLV K V ht₂) (transvections_subset_SLV K V ht₁)

/-- For `1 ≤ f`, `4 ≤ d`, `SU_d(𝔽_{p^f})` is perfect: `[SU, SU] = SU`. -/
theorem commutator_SUV_eq_self (hTrans : ClassicalPolarGeneration)
    {p : ℕ} [Fact p.Prime] {f d : ℕ} (hf : 1 ≤ f) (hd : 4 ≤ d)
    {σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f)}
    (hσ_inv : σ.symm = σ) (hσ_ne : σ ≠ RingEquiv.refl _)
    (B : (Fin d → GaloisField p (2 * f)) → (Fin d → GaloisField p (2 * f)) → GaloisField p (2 * f))
    (hB : IsHermitianForm σ B) :
    ⁅SUV (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B,
      SUV (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B⁆ =
      SUV (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B := by
  let K := GaloisField p (2 * f)
  let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  have hσσ : ∀ z : K, σ (σ z) = z := fun z => by
    conv_lhs => rw [← (RingEquiv.ext_iff.1 hσ_inv z)]
    exact σ.apply_symm_apply z
  refine le_antisymm (subgroup_commutator_self_le _) ?_
  have hunit := hTrans.1 p f d σ B hf hd hσ_inv hσ_ne hB
  conv_lhs => rw [hunit.2.1]
  rw [Subgroup.closure_le]
  rintro g ⟨s, c, hs0, hss, hsc, hg⟩
  have hneg : ∀ (z a : V), B z (-a) = -B z a := fun z a => by
    rw [← neg_one_smul K a, hB.2.1]; ring
  have hg_eq : g =
      ⟨fun x => x + (c * B s x) • s, fun x => x + (-c * B s x) • s,
        fun x => by
          dsimp only
          rw [hB.1, hB.2.1, hss, mul_zero, add_zero]; module,
        fun x => by
          dsimp only
          rw [hB.1, hB.2.1, hss, mul_zero, add_zero]; module⟩ := Equiv.ext hg
  rw [hg_eq]
  obtain ⟨a, ha⟩ := exists_trace_nonzero σ hσ_inv hσ_ne
  let t₀ := σ a + a
  have hσt₀ : σ t₀ = t₀ := by simp only [t₀, map_add, hσσ a]; ring
  let e₁ : V := s
  have he₁e₁ : B e₁ e₁ = 0 := hss
  have hf₀ : ∃ f₀ : V, B e₁ f₀ ≠ 0 := by by_contra h0; push Not at h0; exact hs0 (hB.2.2.2 e₁ h0)
  obtain ⟨f₀, hf₀⟩ := hf₀
  let f₁' := (B e₁ f₀)⁻¹ • f₀
  have hBe₁f₁' : B e₁ f₁' = 1 := by simp only [f₁', hB.2.1, inv_mul_cancel₀ hf₀]
  have hBf₁'e₁ : B f₁' e₁ = 1 := by rw [hB.2.2.1 f₁' e₁, hBe₁f₁', map_one]
  let β := B f₁' f₁'
  have hσβ : σ β = β := (hB.2.2.1 f₁' f₁').symm
  let α := (-β * a) / t₀
  have hα_tr : α + σ α = -β := by
    have hσα : σ α = (-β * σ a) / t₀ := by simp only [α, map_div₀, map_mul, map_neg, hσβ, hσt₀]
    rw [hσα]
    calc (-β * a) / t₀ + (-β * σ a) / t₀ = (-β * (σ a + a)) / t₀ := by ring
      _ = -β * t₀ / t₀ := rfl
      _ = -β := mul_div_cancel_right₀ (-β) ha
  let f₁ := f₁' + α • e₁
  have hBe₁f₁ : B e₁ f₁ = 1 := by simp only [f₁, hB.1, hB.2.1, hBe₁f₁', he₁e₁, mul_zero, add_zero]
  have hBf₁e₁ : B f₁ e₁ = 1 := by rw [hB.2.2.1 f₁ e₁, hBe₁f₁, map_one]
  have hf₁f₁ : B f₁ f₁ = 0 := by
    have hsum : B f₁ f₁ = β + σ α + α := by
      simp only [f₁, hB.1, hermitian_add_left hB, hB.2.1, hermitian_smul_left hB,
        hBe₁f₁', hBf₁'e₁, he₁e₁]
      ring
    rw [hsum, add_assoc β (σ α) α, add_comm (σ α) α, hα_tr, add_neg_cancel]
  let W₁ : Submodule K V :=
    { carrier := {x | B e₁ x = 0 ∧ B f₁ x = 0}
      zero_mem' := ⟨hermitian_zero_right hB _, hermitian_zero_right hB _⟩
      add_mem' := fun ha hb => ⟨by simp [hB.1, ha.1, hb.1], by simp [hB.1, ha.2, hb.2]⟩
      smul_mem' := fun k x hx => ⟨by simp [hB.2.1, hx.1], by simp [hB.2.1, hx.2]⟩ }
  have hsplit : ∀ x : V, x - ((B f₁ x) • e₁ + (B e₁ x) • f₁) ∈ W₁ := fun x => by
    constructor
    · rw [sub_eq_add_neg, hB.1, ← neg_one_smul K ((B f₁ x) • e₁ + _), hB.2.1, hB.1,
        hB.2.1, hB.2.1, he₁e₁, hBe₁f₁]; ring
    · rw [sub_eq_add_neg, hB.1, ← neg_one_smul K ((B f₁ x) • e₁ + _), hB.2.1, hB.1,
        hB.2.1, hB.2.1, hBf₁e₁, hf₁f₁]; ring
  let φ₁ : V ≃ₗ[K] (K × K) × W₁ :=
    { toFun := fun x => ((B f₁ x, B e₁ x), ⟨x - ((B f₁ x) • e₁ + (B e₁ x) • f₁), hsplit x⟩)
      invFun := fun p => p.1.1 • e₁ + p.1.2 • f₁ + p.2.1
      left_inv := fun x => by simp
      right_inv := fun ⟨⟨x₁, x₂⟩, ⟨w, hwe, hwf⟩⟩ => by
        ext
        · simp [hB.1, hB.2.1, hBf₁e₁, hf₁f₁, hwf]
        · simp [hB.1, hB.2.1, he₁e₁, hBe₁f₁, hwe]
        · simp [hB.1, hB.2.1, hBf₁e₁, hf₁f₁, he₁e₁, hBe₁f₁, hwe, hwf]
      map_add' := fun x y => by
        refine Prod.ext (Prod.ext (hB.1 f₁ x y) (hB.1 e₁ x y)) (Subtype.ext ?_)
        change (x + y) - (B f₁ (x + y) • e₁ + B e₁ (x + y) • f₁) =
          (x - (B f₁ x • e₁ + B e₁ x • f₁)) + (y - (B f₁ y • e₁ + B e₁ y • f₁))
        simp only [hB.1, add_smul]; abel
      map_smul' := fun k x => by ext <;> simp [hB.2.1, smul_smul, smul_add, smul_sub] }
  have hW₁_dim : 2 ≤ Module.finrank K W₁ := by
    have hfin := φ₁.finrank_eq
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun] at hfin
    omega
  obtain ⟨e₂, he₂0, he₂e₂⟩ := exists_ne_zero_hermitian_eq_zero hσ_inv hσ_ne
    (B := fun w₁ w₂ : W₁ => B w₁.1 w₂.1)
    ⟨fun x y z => hB.1 _ _ _, fun c x y => hB.2.1 _ _ _,
     fun x y => hB.2.2.1 _ _, fun w hw => Subtype.ext (hB.2.2.2 w.1 fun x => by
      have hx' : x = (B f₁ x) • e₁ + (B e₁ x) • f₁ + (x - ((B f₁ x) • e₁ + (B e₁ x) • f₁)) := by abel
      rw [hx', hB.1, hB.1, hB.2.1, hB.2.1]
      have hwe : B w.1 e₁ = 0 := by rw [hB.2.2.1 w.1 e₁, w.2.1, map_zero]
      have hwf : B w.1 f₁ = 0 := by rw [hB.2.2.1 w.1 f₁, w.2.2, map_zero]
      have hww' : B w.1 (x - (B f₁ x • e₁ + B e₁ x • f₁)) = 0 := hw ⟨_, hsplit x⟩
      rw [hwe, hwf, hww']; ring)⟩ hW₁_dim
  have he₂0' : e₂.1 ≠ 0 := fun hz => he₂0 (Subtype.ext hz)
  have hf₂₀ : ∃ f₂₀ : W₁, B e₂.1 f₂₀.1 ≠ 0 := by
    by_contra h0; push Not at h0
    exact he₂0' (hB.2.2.2 e₂.1 fun x => by
      have hx' : x = (B f₁ x) • e₁ + (B e₁ x) • f₁ + (x - ((B f₁ x) • e₁ + (B e₁ x) • f₁)) := by abel
      rw [hx', hB.1, hB.1, hB.2.1, hB.2.1]
      have hwe : B e₂.1 e₁ = 0 := by rw [hB.2.2.1 e₂.1 e₁, e₂.2.1, map_zero]
      have hwf : B e₂.1 f₁ = 0 := by rw [hB.2.2.1 e₂.1 f₁, e₂.2.2, map_zero]
      have hww' := h0 ⟨_, hsplit x⟩
      rw [hwe, hwf, hww']; ring)
  obtain ⟨f₂₀, hf₂₀⟩ := hf₂₀
  let f₂' := (B e₂.1 f₂₀.1)⁻¹ • f₂₀
  have hBe₂f₂' : B e₂.1 f₂'.1 = 1 := by
    change B e₂.1 ((B e₂.1 f₂₀.1)⁻¹ • f₂₀.1) = 1
    rw [hB.2.1, inv_mul_cancel₀ hf₂₀]
  let β₂ := B f₂'.1 f₂'.1
  have hσβ₂ : σ β₂ = β₂ := (hB.2.2.1 f₂'.1 f₂'.1).symm
  let α₂ := (-β₂ * a) / t₀
  have hα₂_tr : α₂ + σ α₂ = -β₂ := by
    have hσα₂ : σ α₂ = (-β₂ * σ a) / t₀ := by simp only [α₂, map_div₀, map_mul, map_neg, hσβ₂, hσt₀]
    rw [hσα₂]
    calc (-β₂ * a) / t₀ + (-β₂ * σ a) / t₀ = (-β₂ * (σ a + a)) / t₀ := by ring
      _ = -β₂ * t₀ / t₀ := rfl
      _ = -β₂ := mul_div_cancel_right₀ (-β₂) ha
  let f₂ : W₁ := f₂' + α₂ • e₂
  have hBe₂f₂ : B e₂.1 f₂.1 = 1 := by
    change B e₂.1 (f₂'.1 + α₂ • e₂.1) = 1
    simp only [hB.1, hB.2.1, hBe₂f₂', he₂e₂, mul_zero, add_zero]
  have hBf₂e₂ : B f₂.1 e₂.1 = 1 := by rw [hB.2.2.1 f₂.1 e₂.1, hBe₂f₂, map_one]
  have hf₂f₂ : B f₂.1 f₂.1 = 0 := by
    have hBf₂e₂' : B f₂'.1 e₂.1 = 1 := by rw [hB.2.2.1 f₂'.1 e₂.1, hBe₂f₂', map_one]
    have hsum : B f₂.1 f₂.1 = β₂ + α₂ + σ α₂ := by
      change B (f₂'.1 + α₂ • e₂.1) (f₂'.1 + α₂ • e₂.1) = _
      simp only [hB.1, hermitian_add_left hB, hB.2.1, hermitian_smul_left hB,
        hBe₂f₂', hBf₂e₂', he₂e₂]
      ring
    rw [hsum, add_assoc β₂ α₂ (σ α₂), hα₂_tr, add_neg_cancel]
  have hBe₁e₂ : B e₁ e₂.1 = 0 := e₂.2.1
  have hBe₂e₁ : B e₂.1 e₁ = 0 := by rw [hB.2.2.1 e₂.1 e₁, hBe₁e₂, map_zero]
  have hBe₁f₂ : B e₁ f₂.1 = 0 := f₂.2.1
  have hBf₂e₁ : B f₂.1 e₁ = 0 := by rw [hB.2.2.1 f₂.1 e₁, hBe₁f₂, map_zero]
  let lam := -c * σ a / t₀
  have hlam : σ lam - lam = c := by
    have hσlam : σ lam = (-σ c * a) / t₀ := by
      simp only [lam, map_div₀, map_mul, map_neg, hσσ a, hσt₀]
    have hσc : σ c = -c := eq_neg_of_add_eq_zero_left hsc
    rw [hσlam, hσc]
    calc (-(-c) * a) / t₀ - (-c * σ a) / t₀ = c * (σ a + a) / t₀ := by ring
      _ = c * t₀ / t₀ := rfl
      _ = c := mul_div_cancel_right₀ c ha
  let A := uTwoTransv σ hσ_inv B hB hf₂f₂ he₁e₁ hBf₂e₁ 1
  let D := uTwoTransv σ hσ_inv B hB he₁e₁ he₂e₂ hBe₁e₂ lam
  have hAD : ⁅A, D⁆ =
      ⟨fun x => x + (c * B e₁ x) • e₁, fun x => x + (-c * B e₁ x) • e₁,
        fun x => by
          dsimp only; rw [hB.1, hB.2.1, he₁e₁, mul_zero, add_zero]; module,
        fun x => by
          dsimp only; rw [hB.1, hB.2.1, he₁e₁, mul_zero, add_zero]; module⟩ := by
    have hAinv : A⁻¹ = uTwoTransv σ hσ_inv B hB hf₂f₂ he₁e₁ hBf₂e₁ (-1) :=
      inv_eq_of_mul_eq_one_right (Equiv.ext fun x => by
        change (x + (-1 * B e₁ x) • f₂.1 - (σ (-1) * B f₂.1 x) • e₁) +
          (1 * B e₁ (x + (-1 * B e₁ x) • f₂.1 - (σ (-1) * B f₂.1 x) • e₁)) • f₂.1 -
          (σ 1 * B f₂.1 (x + (-1 * B e₁ x) • f₂.1 - (σ (-1) * B f₂.1 x) • e₁)) • e₁ = x
        simp only [hermitian_sub_right hB, hB.1, hB.2.1, hBe₁f₂, he₁e₁, hBf₂e₁, hf₂f₂,
          map_one, map_neg, mul_zero, add_zero, sub_zero]
        module)
    have hDinv : D⁻¹ = uTwoTransv σ hσ_inv B hB he₁e₁ he₂e₂ hBe₁e₂ (-lam) :=
      inv_eq_of_mul_eq_one_right (Equiv.ext fun x => by
        change (x + (-lam * B e₂.1 x) • e₁ - (σ (-lam) * B e₁ x) • e₂.1) +
          (lam * B e₂.1 (x + (-lam * B e₂.1 x) • e₁ - (σ (-lam) * B e₁ x) • e₂.1)) • e₁ -
          (σ lam * B e₁ (x + (-lam * B e₂.1 x) • e₁ - (σ (-lam) * B e₁ x) • e₂.1)) • e₂.1 = x
        simp only [hermitian_sub_right hB, hB.1, hB.2.1, hBe₂e₁, he₂e₂, he₁e₁, hBe₁e₂,
          map_neg, mul_zero, add_zero, sub_zero]
        module)
    change A * D * A⁻¹ * D⁻¹ = _
    rw [hAinv, hDinv]
    refine Equiv.ext fun x => ?_
    change A (D (uTwoTransv σ hσ_inv B hB hf₂f₂ he₁e₁ hBf₂e₁ (-1)
      (uTwoTransv σ hσ_inv B hB he₁e₁ he₂e₂ hBe₁e₂ (-lam) x))) = x + (c * B e₁ x) • e₁
    let y₁ := x + (-lam * B e₂.1 x) • e₁ - (σ (-lam) * B e₁ x) • e₂.1
    have hy₁_e₁ : B e₁ y₁ = B e₁ x := by
      simp only [y₁, hermitian_sub_right hB, hB.1, hB.2.1, he₁e₁, hBe₁e₂, mul_zero, add_zero, sub_zero]
    have hy₁_e₂ : B e₂.1 y₁ = B e₂.1 x := by
      simp only [y₁, hermitian_sub_right hB, hB.1, hB.2.1, hBe₂e₁, he₂e₂, mul_zero, add_zero, sub_zero]
    have hy₁_f₂ : B f₂.1 y₁ = B f₂.1 x + σ lam * B e₁ x := by
      simp only [y₁, hermitian_sub_right hB, hB.1, hB.2.1, hBf₂e₁, hBf₂e₂, map_neg,
        mul_zero, add_zero, mul_one]; ring
    let y₂ := y₁ + (-1 * B e₁ y₁) • f₂.1 - (σ (-1) * B f₂.1 y₁) • e₁
    have hy₂_e₁ : B e₁ y₂ = B e₁ x := by
      simp only [y₂, hermitian_sub_right hB, hB.1, hB.2.1, hBe₁f₂, he₁e₁, hy₁_e₁,
        mul_zero, add_zero, sub_zero]
    have hy₂_e₂ : B e₂.1 y₂ = B e₂.1 x - B e₁ x := by
      simp only [y₂, hermitian_sub_right hB, hB.1, hB.2.1, hBe₂f₂, hBe₂e₁, hy₁_e₁, hy₁_e₂,
        mul_zero, sub_zero]; ring
    have hy₂_f₂ : B f₂.1 y₂ = B f₂.1 x + σ lam * B e₁ x := by
      simp only [y₂, hermitian_sub_right hB, hB.1, hB.2.1, hf₂f₂, hBf₂e₁, hy₁_f₂,
        mul_zero, add_zero, sub_zero]
    let y₃ := y₂ + (lam * B e₂.1 y₂) • e₁ - (σ lam * B e₁ y₂) • e₂.1
    have hy₃_e₁ : B e₁ y₃ = B e₁ x := by
      simp only [y₃, hermitian_sub_right hB, hB.1, hB.2.1, he₁e₁, hBe₁e₂, hy₂_e₁,
        mul_zero, add_zero, sub_zero]
    have hy₃_f₂ : B f₂.1 y₃ = B f₂.1 x := by
      simp only [y₃, hermitian_sub_right hB, hB.1, hB.2.1, hBf₂e₁, hBf₂e₂, hy₂_f₂, hy₂_e₁,
        mul_zero, add_zero, mul_one]; ring
    change y₃ + (1 * B e₁ y₃) • f₂.1 - (σ 1 * B f₂.1 y₃) • e₁ = x + (c * B e₁ x) • e₁
    rw [hy₃_e₁, hy₃_f₂]
    dsimp only [y₃]
    rw [hy₂_e₂, hy₂_e₁]
    dsimp only [y₂]
    rw [hy₁_e₁, hy₁_f₂]
    dsimp only [y₁]
    simp only [map_one, map_neg, one_mul, neg_one_mul]
    rw [← hlam]
    module
  have hmemAD : ⁅A, D⁆ ∈ ⁅SUV K V B, SUV K V B⁆ :=
    Subgroup.commutator_mem_commutator
      (uTwoTransv_mem_SUV σ hσ_inv B hB hf₂f₂ he₁e₁ hBf₂e₁ 1)
      (uTwoTransv_mem_SUV σ hσ_inv B hB he₁e₁ he₂e₂ hBe₁e₂ lam)
  rwa [hAD] at hmemAD

private lemma exists_two_mul_sq_add_mul_sq_eq (K : Type*) [Field K] [Fintype K]
    (h2 : (2 : K) ≠ 0) {q₁ q₂ : K} (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) (c : K) :
    ∃ a b : K, a ^ 2 * q₁ + b ^ 2 * q₂ = c := by
  classical
  let S_sq : Finset K := Finset.univ.image (fun x : K => x ^ 2)
  have hS0 : (0 : K) ∈ S_sq := Finset.mem_image.2 ⟨0, Finset.mem_univ _, zero_pow (by decide)⟩
  have hcardK : Fintype.card K = ∑ s ∈ S_sq, (Finset.univ.filter (fun x : K => x ^ 2 = s)).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun x : K => x ^ 2) (t := S_sq)]
    intro x _
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hfib0 : (Finset.univ.filter (fun x : K => x ^ 2 = 0)).card = 1 := by
    have heq : Finset.univ.filter (fun x : K => x ^ 2 = 0) = ({0} : Finset K) := by
      ext x; simp
    rw [heq, Finset.card_singleton]
  have hfib_le : ∀ s ∈ S_sq.erase 0, (Finset.univ.filter (fun x : K => x ^ 2 = s)).card ≤ 2 := by
    intro s hs
    obtain ⟨x₀, _, hx₀⟩ := Finset.mem_image.1 (Finset.mem_of_mem_erase hs)
    have hsub : Finset.univ.filter (fun x : K => x ^ 2 = s) ⊆ {x₀, -x₀} := by
      intro x hx
      have hsq : x ^ 2 = x₀ ^ 2 := (Finset.mem_filter.1 hx).2.trans hx₀.symm
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact sq_eq_sq_iff_eq_or_eq_neg.1 hsq
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hS_bound : Fintype.card K + 1 ≤ 2 * S_sq.card := by
    have hsplit : S_sq = insert 0 (S_sq.erase 0) := (Finset.insert_erase hS0).symm
    have hsum : ∑ s ∈ S_sq, (Finset.univ.filter (fun x : K => x ^ 2 = s)).card ≤
        1 + 2 * (S_sq.erase 0).card := by
      conv_lhs => rw [hsplit, Finset.sum_insert (Finset.notMem_erase 0 S_sq)]
      rw [hfib0]
      refine Nat.add_le_add_left ?_ 1
      calc ∑ s ∈ S_sq.erase 0, (Finset.univ.filter (fun x : K => x ^ 2 = s)).card
          ≤ ∑ _s ∈ S_sq.erase 0, 2 := Finset.sum_le_sum hfib_le
        _ = 2 * (S_sq.erase 0).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hS_pos : 1 ≤ S_sq.card := Finset.card_pos.2 ⟨0, hS0⟩
    have h_erase : (S_sq.erase 0).card = S_sq.card - 1 := Finset.card_erase_of_mem hS0
    omega
  let S := S_sq.image (fun z => z * q₁)
  let T := S_sq.image (fun z => c - z * q₂)
  have hS_card : S.card = S_sq.card :=
    Finset.card_image_of_injective _ (fun a b hab => mul_right_cancel₀ hq₁ hab)
  have hT_card : T.card = S_sq.card :=
    Finset.card_image_of_injective _ (fun a b hab =>
      mul_right_cancel₀ hq₂ (sub_right_inj.1 hab))
  have hlt : (Finset.univ : Finset K).card < S.card + T.card := by
    rw [Finset.card_univ, hS_card, hT_card]; omega
  have hinter : (S ∩ T).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have hle := Finset.card_le_univ (S ∪ T)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.2 h0)] at hle
    omega
  obtain ⟨z, hz⟩ := hinter
  obtain ⟨hzS, hzT⟩ := Finset.mem_inter.1 hz
  obtain ⟨s₁, hs₁, hzs₁⟩ := Finset.mem_image.1 hzS
  obtain ⟨s₂, hs₂, hzs₂⟩ := Finset.mem_image.1 hzT
  obtain ⟨a, _, ha⟩ := Finset.mem_image.1 hs₁
  obtain ⟨b, _, hb⟩ := Finset.mem_image.1 hs₂
  refine ⟨a, b, ?_⟩
  rw [ha, hb, hzs₁, ← hzs₂]
  ring

lemma polarBilin_symm' {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (x y : V) :
    QuadraticMap.polarBilin Q x y = QuadraticMap.polarBilin Q y x := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.polar_comm]

private lemma polarBilin_apply_sub {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (x y : V) :
    QuadraticMap.polarBilin Q x y = Q (x + y) - Q x - Q y := by
  rw [QuadraticMap.polarBilin_apply_apply]; rfl

lemma polarBilin_self' {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (v : V) :
    QuadraticMap.polarBilin Q v v = 2 * Q v := by
  rw [polarBilin_apply_sub]
  have h2v : v + v = (2 : K) • v := by rw [two_smul]
  rw [h2v, QuadraticMap.map_smul Q, smul_eq_mul]
  ring

private def orthRefl {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (v : V) (hv : Q v ≠ 0) : Perm V where
  toFun x := x - (QuadraticMap.polarBilin Q x v / Q v) • v
  invFun x := x - (QuadraticMap.polarBilin Q x v / Q v) • v
  left_inv x := by
    dsimp only
    have hvv := polarBilin_self' Q v
    have hpol : QuadraticMap.polarBilin Q
        (x - (QuadraticMap.polarBilin Q x v / Q v) • v) v = -QuadraticMap.polarBilin Q x v := by
      rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hvv]
      field_simp [hv]; ring
    rw [hpol, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]
  right_inv x := by
    dsimp only
    have hvv := polarBilin_self' Q v
    have hpol : QuadraticMap.polarBilin Q
        (x - (QuadraticMap.polarBilin Q x v / Q v) • v) v = -QuadraticMap.polarBilin Q x v := by
      rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hvv]
      field_simp [hv]; ring
    rw [hpol, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma orth_basis_quadratic {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (h2 : (2 : K) ≠ 0) (Q : QuadraticForm K V)
    (n : ℕ) : ∀ (W : Submodule K V), Module.finrank K W = n →
      (∀ w : W, (∀ w' : W, QuadraticMap.polarBilin Q w.1 w'.1 = 0) → w = 0) →
      ∃ b : Fin n → W,
        (∀ i, Q (b i).1 ≠ 0) ∧
        (∀ i j, i ≠ j → QuadraticMap.polarBilin Q (b i).1 (b j).1 = 0) := by
  induction n with
  | zero =>
    intro W _ _
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    intro W hWn hWnd
    have hex_nz : ∃ v : W, Q v.1 ≠ 0 := by
      by_contra h0; push Not at h0
      have hpol0 : ∀ x y : W, QuadraticMap.polarBilin Q x.1 y.1 = 0 := fun x y => by
        rw [polarBilin_apply_sub Q x.1 y.1, show x.1 + y.1 = (x + y).1 from rfl,
          h0 (x + y), h0 x, h0 y, sub_zero, sub_zero]
      have hnt : Nontrivial W := by rw [← Module.finrank_pos_iff (R := K)]; omega
      obtain ⟨e, he0⟩ := exists_ne (0 : W)
      exact he0 (hWnd e fun y => hpol0 e y)
    obtain ⟨v, hv⟩ := hex_nz
    have hvv := polarBilin_self' Q v.1
    have hvv_ne : QuadraticMap.polarBilin Q v.1 v.1 ≠ 0 := by rw [hvv]; exact mul_ne_zero h2 hv
    let W' : Submodule K V :=
      { carrier := {x | x ∈ W ∧ QuadraticMap.polarBilin Q v.1 x = 0}
        zero_mem' := ⟨W.zero_mem, map_zero _⟩
        add_mem' := fun ha hb => ⟨W.add_mem ha.1 hb.1, by simp [map_add, ha.2, hb.2]⟩
        smul_mem' := fun a x hx => ⟨W.smul_mem a hx.1, by simp [map_smul, hx.2]⟩ }
    have hsplit : ∀ x : W, x.1 - (QuadraticMap.polarBilin Q v.1 x.1 / QuadraticMap.polarBilin Q v.1 v.1) • v.1 ∈ W' :=
      fun x => by
        refine ⟨W.sub_mem x.2 (W.smul_mem _ v.2), ?_⟩
        simp only [map_sub, map_smul, smul_eq_mul]
        field_simp [hvv_ne]; ring
    let φ : W ≃ₗ[K] K × W' :=
      { toFun := fun x =>
          (QuadraticMap.polarBilin Q v.1 x.1 / QuadraticMap.polarBilin Q v.1 v.1,
            ⟨x.1 - (QuadraticMap.polarBilin Q v.1 x.1 / QuadraticMap.polarBilin Q v.1 v.1) • v.1,
              hsplit x⟩)
        invFun := fun p => ⟨p.1 • v.1 + p.2.1, W.add_mem (W.smul_mem _ v.2) p.2.2.1⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun ⟨a, ⟨w, hwW, hwv⟩⟩ => by
          ext
          · simp [map_add, map_smul, smul_eq_mul, hwv]; field_simp [hvv_ne]
          · simp [map_add, map_smul, smul_eq_mul, hwv]; field_simp [hvv_ne]; module
        map_add' := fun x y => by ext <;> simp [map_add, add_div, add_smul] <;> abel
        map_smul' := fun c x => by
          ext
          · simp [map_smul, smul_eq_mul, mul_div_assoc]
          · simp [map_smul, smul_eq_mul, mul_div_assoc, smul_smul, smul_sub] }
    have hW'_dim : Module.finrank K W' = n := by
      have h := φ.finrank_eq
      rw [Module.finrank_prod, Module.finrank_self, hWn] at h
      omega
    have hW'_nd : ∀ w : W', (∀ w' : W', QuadraticMap.polarBilin Q w.1 w'.1 = 0) → w = 0 :=
      fun w hw => Subtype.ext (congrArg (Subtype.val : W → V) (hWnd ⟨w.1, w.2.1⟩ fun x => by
        have hx' : x.1 = (QuadraticMap.polarBilin Q v.1 x.1 / QuadraticMap.polarBilin Q v.1 v.1) • v.1 +
            (x.1 - (QuadraticMap.polarBilin Q v.1 x.1 / QuadraticMap.polarBilin Q v.1 v.1) • v.1) := by abel
        rw [hx', map_add, map_smul, smul_eq_mul]
        have hwv : QuadraticMap.polarBilin Q w.1 v.1 = 0 := by
          rw [polarBilin_symm', w.2.2]
        have hww' := hw ⟨_, hsplit x⟩
        rw [hwv, hww', mul_zero, add_zero]))
    obtain ⟨b', hb'q, hb'o⟩ := ih W' hW'_dim hW'_nd
    refine ⟨Fin.cons v (fun i => ⟨(b' i).1, (b' i).2.1⟩), ?_, ?_⟩
    · intro i; refine Fin.cases hv hb'q i
    · intro i j hij
      revert hij
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases (fun h => absurd rfl h) (fun j' _ => (b' j').2.2) j
      · intro i'
        refine Fin.cases (fun _ => by rw [polarBilin_symm']; exact (b' i').2.2)
          (fun j' h' => hb'o i' j' (fun h => h' (congrArg Fin.succ h))) j

private lemma negPerm_mem_commutator_OmegaV {p e d : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd : 6 ≤ d)
    (heven : Even d) (hp2 : p ≠ 2)
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    (hQn : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hOrth_r : ∀ v w : Fin d → GaloisField p e, Q v ≠ 0 → Q w ≠ 0 →
      ∃ r_vw ∈ SOV (GaloisField p e) (Fin d → GaloisField p e) Q,
        (∀ x, r_vw x =
          (x - (QuadraticMap.polarBilin Q x w / Q w) • w) -
            (QuadraticMap.polarBilin Q (x - (QuadraticMap.polarBilin Q x w / Q w) • w) v / Q v) • v) ∧
        (r_vw ∈ OmegaV (GaloisField p e) (Fin d → GaloisField p e) Q ↔ IsSquare (Q v / Q w)))
    (hneg : (⟨fun x => -x, fun x => -x, neg_neg, neg_neg⟩ : Perm (Fin d → GaloisField p e)) ∈
      OmegaV (GaloisField p e) (Fin d → GaloisField p e) Q) :
    (⟨fun x => -x, fun x => -x, neg_neg, neg_neg⟩ : Perm (Fin d → GaloisField p e)) ∈
      ⁅OmegaV (GaloisField p e) (Fin d → GaloisField p e) Q,
        OmegaV (GaloisField p e) (Fin d → GaloisField p e) Q⁆ := by
  classical
  let K := GaloisField p e
  let V := Fin d → K
  let Ω := OmegaV K V Q
  let _ : Fintype K := Fintype.ofFinite K
  let _ : NeZero d := ⟨by omega⟩
  let _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have h2 : (2 : K) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).1 (by simpa using h0)
    have hpeq := (Nat.dvd_prime Nat.prime_two).1 hdvd |>.resolve_left (Fact.out : p.Prime).ne_one
    exact hp2 hpeq
  have hpol_self : ∀ v : V, QuadraticMap.polarBilin Q v v = 2 * Q v := fun v =>
    polarBilin_self' Q v
  have hr_eq : ∀ {v w : V} (hv : Q v ≠ 0) (hw : Q w ≠ 0),
      ∃ r ∈ SOV K V Q, r = orthRefl Q v hv * orthRefl Q w hw ∧
        (r ∈ Ω ↔ IsSquare (Q v / Q w)) := fun {v w} hv hw => by
    obtain ⟨r, hrSO, hrx, hrom⟩ := hOrth_r v w hv hw
    exact ⟨r, hrSO, Equiv.ext hrx, hrom⟩
  obtain ⟨u₀, hu₀q, hu₀o⟩ := orth_basis_quadratic h2 Q d ⊤
    (by rw [finrank_top]; exact Module.finrank_fin_fun K)
    (fun w hw => Subtype.ext (hQn.1 w.1 fun x => hw ⟨x, trivial⟩))
  let b₀ : Fin d → V := fun i => (u₀ i).1
  have hb₀q : ∀ i, Q (b₀ i) ≠ 0 := hu₀q
  have hb₀o : ∀ i j, i ≠ j → QuadraticMap.polarBilin Q (b₀ i) (b₀ j) = 0 := hu₀o
  let c₀ : K := Q (b₀ ⟨0, by omega⟩)
  have hc₀ : c₀ ≠ 0 := hb₀q ⟨0, by omega⟩
  -- Inductively make `Q (b i) = c₀` for all `i < d - 1`
  have hex_prefix : ∀ k : ℕ, k ≤ d - 1 →
      ∃ b : Fin d → V, (∀ i, Q (b i) ≠ 0) ∧
        (∀ i j, i ≠ j → QuadraticMap.polarBilin Q (b i) (b j) = 0) ∧
        (∀ i : Fin d, i.1 < k → Q (b i) = c₀) := by
    intro k hk
    induction k with
    | zero => exact ⟨b₀, hb₀q, hb₀o, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨b, hbq, hbo, hbpre⟩ := ih (by omega)
      let i₀ : Fin d := ⟨k, by omega⟩
      let i₁ : Fin d := ⟨d - 1, by omega⟩
      have hi₀₁ : i₀ ≠ i₁ := Fin.ne_of_val_ne (by dsimp [i₀, i₁]; omega)
      obtain ⟨α, β, hαβ⟩ := exists_two_mul_sq_add_mul_sq_eq K h2 (hbq i₀) (hbq i₁) c₀
      let w₁ : V := α • b i₀ + β • b i₁
      let w₂ : V := (β * Q (b i₁)) • b i₀ - (α * Q (b i₀)) • b i₁
      have hQ12 : ∀ (x y : K), Q (x • b i₀ + y • b i₁) = x ^ 2 * Q (b i₀) + y ^ 2 * Q (b i₁) := by
        intro x y
        rw [QuadraticMap.map_add Q, QuadraticMap.map_smul Q, QuadraticMap.map_smul Q,
          ← QuadraticMap.polarBilin_apply_apply Q]
        simp only [smul_eq_mul, map_smul, LinearMap.smul_apply, hbo i₀ i₁ hi₀₁]
        ring
      have hQw₁ : Q w₁ = c₀ := by rw [hQ12, hαβ]
      have hQw₂ : Q w₂ = Q (b i₀) * Q (b i₁) * c₀ := by
        have : w₂ = (β * Q (b i₁)) • b i₀ + (-(α * Q (b i₀))) • b i₁ := by
          simp only [w₂, neg_smul, sub_eq_add_neg]
        rw [this, hQ12]
        calc (β * Q (b i₁)) ^ 2 * Q (b i₀) + (-(α * Q (b i₀))) ^ 2 * Q (b i₁)
            = Q (b i₀) * Q (b i₁) * (α ^ 2 * Q (b i₀) + β ^ 2 * Q (b i₁)) := by ring
          _ = Q (b i₀) * Q (b i₁) * c₀ := by rw [hαβ]
      have hQw₂_ne : Q w₂ ≠ 0 := by rw [hQw₂]; exact mul_ne_zero (mul_ne_zero (hbq i₀) (hbq i₁)) hc₀
      have hBw₁₂ : QuadraticMap.polarBilin Q w₁ w₂ = 0 := by
        simp only [w₁, w₂, map_add, map_sub, LinearMap.add_apply,
          map_smul, LinearMap.smul_apply, smul_eq_mul,
          hbo i₀ i₁ hi₀₁, (polarBilin_symm' Q (b i₁) (b i₀)).trans (hbo i₀ i₁ hi₀₁), hpol_self]
        ring
      let b' : Fin d → V := fun i => if i = i₀ then w₁ else if i = i₁ then w₂ else b i
      refine ⟨b', fun i => ?_, fun i j hij => ?_, fun i hi => ?_⟩
      · by_cases h1 : i = i₀
        · simp [b', h1, hQw₁, hc₀]
        · by_cases h2' : i = i₁
          · simp [b', h1, h2', hi₀₁.symm, hQw₂_ne]
          · simp [b', h1, h2', hbq i]
      · have horth_w : ∀ {z : V} {j : Fin d}, z = w₁ ∨ z = w₂ → j ≠ i₀ → j ≠ i₁ →
            QuadraticMap.polarBilin Q z (b j) = 0 := by
          intro z j hz hj0 hj1
          rcases hz with rfl | rfl
          · simp [w₁, map_add, map_smul, hbo i₀ j hj0.symm, hbo i₁ j hj1.symm]
          · simp [w₂, map_sub, map_smul, hbo i₀ j hj0.symm, hbo i₁ j hj1.symm]
        by_cases hi0 : i = i₀ <;> by_cases hj0 : j = i₀
        · exact absurd (hi0.trans hj0.symm) hij
        · subst hi0; by_cases hj1 : j = i₁
          · subst hj1; simp [b', hi₀₁.symm, hBw₁₂]
          · simp only [b', ite_eq_left_iff.2 (fun h => absurd rfl h), if_neg hj0, if_neg hj1]
            exact horth_w (Or.inl rfl) hj0 hj1
        · subst hj0; by_cases hi1 : i = i₁
          · subst hi1; simp only [b', if_neg hi₀₁.symm, ite_eq_left_iff.2 (fun h => absurd rfl h)]
            rw [polarBilin_symm']; exact hBw₁₂
          · simp only [b', if_neg hi0, if_neg hi1, if_pos rfl]
            rw [polarBilin_symm']
            exact horth_w (Or.inl rfl) hi0 hi1
        · by_cases hi1 : i = i₁ <;> by_cases hj1 : j = i₁
          · exact absurd (hi1.trans hj1.symm) hij
          · subst hi1; simp only [b', if_neg hi0, if_pos rfl, if_neg hj0, if_neg hj1]
            exact horth_w (Or.inr rfl) hj0 hj1
          · subst hj1; simp only [b', if_neg hi0, if_neg hi1, if_neg hj0, if_pos rfl]
            rw [polarBilin_symm']
            exact horth_w (Or.inr rfl) hi0 hi1
          · simp [b', hi0, hi1, hj0, hj1, hbo i j hij]
      · by_cases h1 : i = i₀
        · simp [b', h1, hQw₁]
        · have hne1 : i ≠ i₁ := Fin.ne_of_val_ne (by dsimp [i₁]; omega)
          have hlt_k : i.1 < k := by
            have hne_val : i.1 ≠ k := fun h => h1 (Fin.ext h)
            omega
          simp [b', h1, hne1, hbpre i hlt_k]
  obtain ⟨b_pre, hb_pre_q, hb_pre_o, hb_pre_eq⟩ := hex_prefix (d - 1) le_rfl
  -- Check `orthRefl` action on orthogonal family
  have horth_basis_lin : ∀ (u : Fin d → V), (∀ i, Q (u i) ≠ 0) →
      (∀ i j, i ≠ j → QuadraticMap.polarBilin Q (u i) (u j) = 0) →
      ∀ (f g : Perm V), (∃ L : V ≃ₗ[K] V, f = L.toEquiv) → (∃ L : V ≃ₗ[K] V, g = L.toEquiv) →
      (∀ i, f (u i) = g (u i)) → f = g := by
    intro u huq huo f g ⟨Lf, hLf⟩ ⟨Lg, hLg⟩ hfg
    have hli : LinearIndependent K u := by
      rw [Fintype.linearIndependent_iff]
      intro coeff hsum j
      have hp : QuadraticMap.polarBilin Q (∑ i, coeff i • u i) (u j) = 0 := by
        rw [hsum, map_zero, LinearMap.zero_apply]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at hp
      have hsingle : coeff j * QuadraticMap.polarBilin Q (u j) (u j) = 0 := by
        rw [← hp, eq_comm]
        refine Finset.sum_eq_single j (fun i _ hij => ?_) (fun h => absurd (Finset.mem_univ j) h)
        rw [huo i j hij, mul_zero]
      rw [hpol_self] at hsingle
      exact (mul_eq_zero.1 hsingle).resolve_right (mul_ne_zero h2 (huq j))
    have hspan : Submodule.span K (Set.range u) = ⊤ :=
      hli.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin]; dsimp [V]; rw [Module.finrank_fin_fun])
    have hL_eq : Lf = Lg := LinearEquiv.toLinearMap_injective <| by
      refine LinearMap.ext_on_range (f := Lf.toLinearMap) (g := Lg.toLinearMap) hspan fun i => ?_
      change Lf.toEquiv (u i) = Lg.toEquiv (u i)
      rw [← hLf, ← hLg]
      exact hfg i
    rw [hLf, hLg, hL_eq]
  have horthRefl_lin : ∀ {v : V} (hv : Q v ≠ 0), ∃ L : V ≃ₗ[K] V, orthRefl Q v hv = L.toEquiv := by
    intro v hv
    refine ⟨{ toEquiv := orthRefl Q v hv
              map_add' := fun x y => by
                change (x + y) - (QuadraticMap.polarBilin Q (x + y) v / Q v) • v =
                  (x - (QuadraticMap.polarBilin Q x v / Q v) • v) +
                    (y - (QuadraticMap.polarBilin Q y v / Q v) • v)
                simp only [map_add, LinearMap.add_apply, add_div, add_smul]; abel
              map_smul' := fun a x => by
                change a • x - (QuadraticMap.polarBilin Q (a • x) v / Q v) • v =
                  a • (x - (QuadraticMap.polarBilin Q x v / Q v) • v)
                simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_div_assoc, smul_sub,
                  smul_smul] }, rfl⟩
  have hneg_lin : ∃ L : V ≃ₗ[K] V,
      (⟨fun x => -x, fun x => -x, neg_neg, neg_neg⟩ : Perm V) = L.toEquiv :=
    ⟨{ toEquiv := ⟨fun x => -x, fun x => -x, neg_neg, neg_neg⟩
       map_add' := neg_add
       map_smul' := fun m x => (smul_neg m x).symm }, rfl⟩
  have hrefl_on : ∀ {u : Fin d → V} (huq : ∀ i, Q (u i) ≠ 0)
      (huo : ∀ i j, i ≠ j → QuadraticMap.polarBilin Q (u i) (u j) = 0)
      (i j : Fin d),
      orthRefl Q (u i) (huq i) (u j) = if j = i then - u j else u j := by
    intro u huq huo i j
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl]
      change u j - (QuadraticMap.polarBilin Q (u j) (u j) / Q (u j)) • u j = - u j
      rw [hpol_self, mul_div_cancel_right₀ _ (huq j)]
      module
    · rw [if_neg hji]
      change u j - (QuadraticMap.polarBilin Q (u j) (u i) / Q (u i)) • u i = u j
      rw [huo j i hji, zero_div, zero_smul, sub_zero]
  -- Deduce `IsSquare (c₀ / Q (b_pre ⟨d - 1, _⟩))` from `negPerm ∈ Ω`
  obtain ⟨m, hdm⟩ := heven
  have hdm2 : d = 2 * m := by omega
  let pairStep : ∀ (u : Fin d → V) (huq : ∀ i, Q (u i) ≠ 0) (k : ℕ) (hk : 2 * (k + 1) ≤ d), Perm V :=
    fun u huq k hk =>
      orthRefl Q (u ⟨2 * k, by omega⟩) (huq _) * orthRefl Q (u ⟨2 * k + 1, by omega⟩) (huq _)
  let prod_pair : ∀ (u : Fin d → V) (huq : ∀ i, Q (u i) ≠ 0) (n : ℕ) (hn : 2 * n ≤ d), Perm V :=
    fun u huq n => Nat.rec (fun _ => 1)
      (fun k ih hk => ih (by omega) * pairStep u huq k hk) n
  have hprod_eq : ∀ (u : Fin d → V) (huq : ∀ i, Q (u i) ≠ 0)
      (huo : ∀ i j, i ≠ j → QuadraticMap.polarBilin Q (u i) (u j) = 0)
      (n : ℕ) (hn : 2 * n ≤ d) (j : Fin d),
      prod_pair u huq n hn (u j) = if j.1 < 2 * n then -u j else u j := by
    intro u huq huo n
    induction n with
    | zero =>
      intro hn j
      change (1 : Perm V) (u j) = if j.1 < 0 then -u j else u j
      simp
    | succ n ih =>
      intro hn j
      change (prod_pair u huq n (by omega) * pairStep u huq n hn) (u j) =
        if j.1 < 2 * (n + 1) then -u j else u j
      rw [Perm.mul_apply]
      let i₂ : Fin d := ⟨2 * n, by omega⟩
      let i₁ : Fin d := ⟨2 * n + 1, by omega⟩
      have hi₂₁ : i₂ ≠ i₁ := Fin.ne_of_val_ne (by dsimp [i₂, i₁]; omega)
      have hpair : pairStep u huq n hn (u j) =
          if j = i₂ ∨ j = i₁ then -u j else u j := by
        dsimp only [pairStep]
        rw [Perm.mul_apply, hrefl_on huq huo i₁ j]
        by_cases hj1 : j = i₁
        · subst hj1
          have hL₂_neg : orthRefl Q (u i₂) (huq i₂) (-u i₁) =
              -(orthRefl Q (u i₂) (huq i₂) (u i₁)) := by
            obtain ⟨L', hL'⟩ := horthRefl_lin (huq i₂)
            rw [hL']; exact L'.map_neg (u i₁)
          rw [if_pos rfl, if_pos (Or.inr rfl), hL₂_neg, hrefl_on huq huo i₂ i₁, if_neg hi₂₁.symm]
        · rw [if_neg hj1, hrefl_on huq huo i₂ j]
          by_cases hj2 : j = i₂
          · simp [hj2, hj1]
          · simp [hj2, hj1]
      have hlin_pref : ∀ x, prod_pair u huq n (by omega) (-x) =
          -(prod_pair u huq n (by omega) x) := by
        intro x
        have hlin : ∀ k (hk : 2 * k ≤ d), ∃ L : V ≃ₗ[K] V, prod_pair u huq k hk = L.toEquiv := by
          intro k
          induction k with
          | zero => intro _; exact ⟨LinearEquiv.refl K V, rfl⟩
          | succ k ihk =>
            intro hk
            obtain ⟨Lk, hLk⟩ := ihk (by omega)
            obtain ⟨La, hLa⟩ := horthRefl_lin (huq ⟨2 * k, by omega⟩)
            obtain ⟨Lb, hLb⟩ := horthRefl_lin (huq ⟨2 * k + 1, by omega⟩)
            exact ⟨(Lb.trans La).trans Lk, by
              change prod_pair u huq k (by omega) * pairStep u huq k hk = _
              dsimp only [pairStep]
              rw [hLk, hLa, hLb]; rfl⟩
        obtain ⟨Lp, hLp⟩ := hlin n (by omega)
        rw [hLp]; exact Lp.map_neg x
      rw [hpair]
      by_cases hlt : j.1 < 2 * n
      · have hnj : ¬(j = i₂ ∨ j = i₁) := by
          rintro (rfl | rfl) <;> dsimp [i₂, i₁] at hlt <;> omega
        rw [if_neg hnj, ih (by omega) j, if_pos hlt, if_pos (by omega)]
      · by_cases hj2 : j = i₂
        · rw [if_pos (Or.inl hj2), hlin_pref, ih (by omega) j, if_neg hlt, if_pos (by
            have := congrArg Fin.val hj2; dsimp [i₂] at this; omega)]
        · by_cases hj1 : j = i₁
          · rw [if_pos (Or.inr hj1), hlin_pref, ih (by omega) j, if_neg hlt, if_pos (by
              have := congrArg Fin.val hj1; dsimp [i₁] at this; omega)]
          · have hnj : ¬(j = i₂ ∨ j = i₁) := fun h => h.elim hj2 hj1
            have hj_lt2 : ¬j.1 < 2 * (n + 1) := fun h => by
              have hne2 : j.1 ≠ 2 * n := fun heq => hj2 (Fin.ext heq)
              have hne1 : j.1 ≠ 2 * n + 1 := fun heq => hj1 (Fin.ext heq)
              omega
            rw [if_neg hnj, ih (by omega) j, if_neg hlt, if_neg hj_lt2]
  have hprod_full : ∀ (u : Fin d → V) (huq : ∀ i, Q (u i) ≠ 0)
      (huo : ∀ i j, i ≠ j → QuadraticMap.polarBilin Q (u i) (u j) = 0),
      prod_pair u huq m (by omega) =
        (⟨fun x => -x, fun x => -x, neg_neg, neg_neg⟩ : Perm V) := by
    intro u huq huo
    have hlin_p : ∃ L : V ≃ₗ[K] V, prod_pair u huq m (by omega) = L.toEquiv := by
      have : ∀ (k : ℕ) (hk : 2 * k ≤ d),
          ∃ L : V ≃ₗ[K] V, prod_pair u huq k hk = L.toEquiv := fun k => by
        induction k with
        | zero => intro _; exact ⟨LinearEquiv.refl K V, rfl⟩
        | succ k ihk =>
          intro hk
          obtain ⟨Lk, hLk⟩ := ihk (by omega)
          obtain ⟨La, hLa⟩ := horthRefl_lin (huq ⟨2 * k, by omega⟩)
          obtain ⟨Lb, hLb⟩ := horthRefl_lin (huq ⟨2 * k + 1, by omega⟩)
          exact ⟨(Lb.trans La).trans Lk, by
            change prod_pair u huq k (by omega) * pairStep u huq k hk = _
            dsimp only [pairStep]
            rw [hLk, hLa, hLb]; rfl⟩
      exact this m (by omega)
    refine horth_basis_lin u huq huo _ _ hlin_p hneg_lin fun j => ?_
    rw [hprod_eq u huq huo, if_pos (by omega)]
    rfl
  have hprod_step : ∀ u huq (k : ℕ) (hk : 2 * (k + 1) ≤ d),
      prod_pair u huq (k + 1) hk = prod_pair u huq k (by omega) * pairStep u huq k hk :=
    fun _ _ _ _ => rfl
  have hsq_last : IsSquare (Q (b_pre ⟨d - 2, by omega⟩) / Q (b_pre ⟨d - 1, by omega⟩)) := by
    have hpref_mem : prod_pair b_pre hb_pre_q (m - 1) (by omega) ∈ Ω := by
      have hind : ∀ k (hk : 2 * k ≤ d), k ≤ m - 1 → prod_pair b_pre hb_pre_q k hk ∈ Ω := by
        intro k
        induction k with
        | zero => intro _ _; exact Ω.one_mem
        | succ k ihk =>
          intro hk hkm
          have hstep : pairStep b_pre hb_pre_q k hk ∈ Ω := by
            obtain ⟨r, _, hreq, hrom⟩ := hr_eq (hb_pre_q ⟨2 * k, by omega⟩)
              (hb_pre_q ⟨2 * k + 1, by omega⟩)
            dsimp only [pairStep]
            rw [← hreq, hrom, hb_pre_eq ⟨2 * k, by omega⟩ (by dsimp; omega),
              hb_pre_eq ⟨2 * k + 1, by omega⟩ (by dsimp; omega), div_self hc₀]
            exact IsSquare.one
          exact Ω.mul_mem (ihk (by omega) (by omega)) hstep
      exact hind (m - 1) (by omega) le_rfl
    have hlast_eq :
        prod_pair b_pre hb_pre_q m (by omega) =
          prod_pair b_pre hb_pre_q (m - 1) (by omega) *
          pairStep b_pre hb_pre_q (m - 1) (by omega) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      subst hk
      exact hprod_step b_pre hb_pre_q k (by omega)
    have hpair_mem : pairStep b_pre hb_pre_q (m - 1) (by omega) ∈ Ω := by
      have hprod_in : prod_pair b_pre hb_pre_q m (by omega) ∈ Ω := by
        rw [hprod_full b_pre hb_pre_q hb_pre_o]; exact hneg
      rw [hlast_eq] at hprod_in
      exact (Ω.mul_mem_cancel_left hpref_mem).1 hprod_in
    obtain ⟨r, _, hreq, hrom⟩ := hr_eq (hb_pre_q ⟨d - 2, by omega⟩) (hb_pre_q ⟨d - 1, by omega⟩)
    rw [← hrom, hreq]
    have hi2 : (⟨d - 2, by omega⟩ : Fin d) = ⟨2 * (m - 1), by omega⟩ := Fin.ext (by dsimp; omega)
    have hi1 : (⟨d - 1, by omega⟩ : Fin d) = ⟨2 * (m - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    simpa only [pairStep, hi2, hi1] using hpair_mem
  -- Rescale `b_pre ⟨d - 1, _⟩` so ALL `d` basis vectors have `Q (b i) = c₀`
  obtain ⟨s, hs⟩ := hsq_last
  have hs0 : s ≠ 0 := fun hz => by
    rw [hz, mul_zero] at hs
    exact div_ne_zero (hb_pre_q ⟨d - 2, by omega⟩) (hb_pre_q ⟨d - 1, by omega⟩) hs
  have hs_last : Q (b_pre ⟨d - 1, by omega⟩) = (s⁻¹) ^ 2 * c₀ := by
    have heq2 : Q (b_pre ⟨d - 2, by omega⟩) = c₀ := hb_pre_eq ⟨d - 2, by omega⟩ (by dsimp; omega)
    rw [heq2, div_eq_iff (hb_pre_q ⟨d - 1, by omega⟩)] at hs
    have hmul : c₀ = (s * s) * Q (b_pre ⟨d - 1, by omega⟩) := hs
    calc Q (b_pre ⟨d - 1, by omega⟩) = (s⁻¹ * s⁻¹) * ((s * s) * Q (b_pre ⟨d - 1, by omega⟩)) := by
          field_simp [hs0]
      _ = (s⁻¹) ^ 2 * c₀ := by rw [← hmul]; ring
  let b : Fin d → V := fun i => if i = ⟨d - 1, by omega⟩ then s • b_pre i else b_pre i
  have hbq : ∀ i, Q (b i) = c₀ := fun i => by
    by_cases hi : i = ⟨d - 1, by omega⟩
    · subst hi
      simp only [b, if_pos rfl, QuadraticMap.map_smul Q, smul_eq_mul, hs_last]
      field_simp [hs0]
    · simp only [b, if_neg hi]
      exact hb_pre_eq i (by have := i.2; have := Fin.val_ne_of_ne hi; dsimp at this; omega)
  have hbq_ne : ∀ i, Q (b i) ≠ 0 := fun i => by rw [hbq i]; exact hc₀
  have hbo : ∀ i j, i ≠ j → QuadraticMap.polarBilin Q (b i) (b j) = 0 := fun i j hij => by
    by_cases hi : i = ⟨d - 1, by omega⟩ <;> by_cases hj : j = ⟨d - 1, by omega⟩
    · exact absurd (hi.trans hj.symm) hij
    · simp only [b, if_pos hi, if_neg hj, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hb_pre_o i j hij, mul_zero]
    · simp only [b, if_neg hi, if_pos hj, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hb_pre_o i j hij, mul_zero]
    · simp only [b, if_neg hi, if_neg hj, hb_pre_o i j hij]
  -- Show each `orthRefl (b (2t)) * orthRefl (b (2t+1)) ∈ [Ω, Ω]` via `[r_{w, w'}, r_{b i, b k₃}]`
  have hpair_comm : ∀ i j : Fin d, i ≠ j →
      orthRefl Q (b i) (hbq_ne i) * orthRefl Q (b j) (hbq_ne j) ∈ ⁅Ω, Ω⁆ := by
    intro i j hij
    have hrem : ∃ k₁ k₂ k₃ : Fin d,
        k₁ ≠ i ∧ k₁ ≠ j ∧ k₂ ≠ i ∧ k₂ ≠ j ∧ k₃ ≠ i ∧ k₃ ≠ j ∧
        k₁ ≠ k₂ ∧ k₁ ≠ k₃ ∧ k₂ ≠ k₃ := by
      have pick : ∀ (S : Finset (Fin d)), S.card ≤ 4 → ∃ k : Fin d, k ∉ S := fun S hS => by
        have hlt : S.card < Fintype.card (Fin d) := by rw [Fintype.card_fin]; omega
        obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨k, hk⟩
      have h2card : ({i, j} : Finset (Fin d)).card ≤ 2 := Finset.card_le_two
      obtain ⟨k₁, hk₁⟩ := pick {i, j} (h2card.trans (by decide))
      have h3card : ({i, j, k₁} : Finset (Fin d)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right (Finset.card_le_two : ({j, k₁} : Finset (Fin d)).card ≤ 2) 1)
      obtain ⟨k₂, hk₂⟩ := pick {i, j, k₁} (h3card.trans (by decide))
      have h4card : ({i, j, k₁, k₂} : Finset (Fin d)).card ≤ 4 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans
            (Nat.add_le_add_right (Finset.card_le_two : ({k₁, k₂} : Finset (Fin d)).card ≤ 2) 1)) 1)
      obtain ⟨k₃, hk₃⟩ := pick {i, j, k₁, k₂} h4card
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk₁ hk₂ hk₃
      exact ⟨k₁, k₂, k₃, hk₁.1, hk₁.2, hk₂.1, hk₂.2.1, hk₃.1, hk₃.2.1,
        Ne.symm hk₂.2.2, Ne.symm hk₃.2.2.1, Ne.symm hk₃.2.2.2⟩
    obtain ⟨k₁, k₂, k₃, hk₁i, hk₁j, hk₂i, hk₂j, hk₃i, hk₃j, hk₁₂, hk₁₃, hk₂₃⟩ := hrem
    let w := b i + b j + b k₁ + b k₂
    let w' := b i + b j - b k₁ - b k₂
    have hQ4 : ∀ (s₁ s₂ : K), s₁ ^ 2 = 1 → s₂ ^ 2 = 1 →
        Q (b i + b j + s₁ • b k₁ + s₂ • b k₂) = 4 * c₀ := by
      intro s₁ s₂ hs₁ hs₂
      have hp4 : ∀ x y z t : V,
          QuadraticMap.polarBilin Q x y = 0 → QuadraticMap.polarBilin Q x z = 0 →
          QuadraticMap.polarBilin Q x t = 0 → QuadraticMap.polarBilin Q y z = 0 →
          QuadraticMap.polarBilin Q y t = 0 → QuadraticMap.polarBilin Q z t = 0 →
          Q (x + y + z + t) = Q x + Q y + Q z + Q t := by
        intro x y z t hxy hxz hxt hyz hyt hzt
        simp only [QuadraticMap.map_add Q, ← QuadraticMap.polarBilin_apply_apply Q]
        simp only [map_add, LinearMap.add_apply, hxy, hxz, hxt, hyz, hyt, hzt]
        ring
      have h1 : Q (b i + b j + s₁ • b k₁ + s₂ • b k₂) =
          Q (b i) + Q (b j) + Q (s₁ • b k₁) + Q (s₂ • b k₂) :=
        hp4 _ _ _ _ (hbo i j hij)
          (by rw [map_smul, hbo i k₁ hk₁i.symm, smul_zero])
          (by rw [map_smul, hbo i k₂ hk₂i.symm, smul_zero])
          (by rw [map_smul, hbo j k₁ hk₁j.symm, smul_zero])
          (by rw [map_smul, hbo j k₂ hk₂j.symm, smul_zero])
          (by simp [map_smul, hbo k₁ k₂ hk₁₂])
      rw [h1, QuadraticMap.map_smul Q, QuadraticMap.map_smul Q]
      simp only [smul_eq_mul, ← sq, hs₁, hs₂, hbq i, hbq j, hbq k₁, hbq k₂]
      ring
    have hQw : Q w = 4 * c₀ := by simpa [w] using hQ4 1 1 (one_pow 2) (one_pow 2)
    have hQw' : Q w' = 4 * c₀ := by
      have hw' : w' = b i + b j + (-1 : K) • b k₁ + (-1 : K) • b k₂ := by simp [w']; abel
      rw [hw']; exact hQ4 (-1) (-1) (by ring) (by ring)
    have h4c₀ : 4 * c₀ ≠ 0 := mul_ne_zero (by
      have : (4 : K) = 2 * 2 := by ring
      rw [this]; exact mul_ne_zero h2 h2) hc₀
    have hQw_ne : Q w ≠ 0 := by rw [hQw]; exact h4c₀
    have hQw'_ne : Q w' ≠ 0 := by rw [hQw']; exact h4c₀
    obtain ⟨A, _, hAeq, hAom⟩ := hr_eq hQw_ne hQw'_ne
    have hA_mem : A ∈ Ω := by rw [hAom, hQw, hQw', div_self h4c₀]; exact IsSquare.one
    obtain ⟨B_r, _, hBeq, hBom⟩ := hr_eq (hbq_ne i) (hbq_ne k₃)
    have hB_mem : B_r ∈ Ω := by
      rw [hBom, hbq i, hbq k₃, div_self hc₀]; exact IsSquare.one
    obtain ⟨T, _, hTeq, _⟩ := hr_eq (hbq_ne i) (hbq_ne j)
    have hAB_comm : ⁅A, B_r⁆ = T := by
      have hlin_A : ∃ L : V ≃ₗ[K] V, A = L.toEquiv := by
        rw [hAeq]
        obtain ⟨Lw, hLw⟩ := horthRefl_lin hQw_ne
        obtain ⟨Lw', hLw'⟩ := horthRefl_lin hQw'_ne
        exact ⟨Lw'.trans Lw, by rw [hLw, hLw']; rfl⟩
      have hlin_B : ∃ L : V ≃ₗ[K] V, B_r = L.toEquiv := by
        rw [hBeq]
        obtain ⟨Li, hLi⟩ := horthRefl_lin (hbq_ne i)
        obtain ⟨Lk, hLk⟩ := horthRefl_lin (hbq_ne k₃)
        exact ⟨Lk.trans Li, by rw [hLi, hLk]; rfl⟩
      have hlin_AB : ∃ L : V ≃ₗ[K] V, ⁅A, B_r⁆ = L.toEquiv := by
        obtain ⟨LA, hLA⟩ := hlin_A
        obtain ⟨LB, hLB⟩ := hlin_B
        rw [commutatorElement_def]
        exact ⟨LB.symm.trans (LA.symm.trans (LB.trans LA)), by rw [hLA, hLB]; rfl⟩
      have hlin_T : ∃ L : V ≃ₗ[K] V, T = L.toEquiv := by
        rw [hTeq]
        obtain ⟨Li, hLi⟩ := horthRefl_lin (hbq_ne i)
        obtain ⟨Lj, hLj⟩ := horthRefl_lin (hbq_ne j)
        exact ⟨Lj.trans Li, by rw [hLi, hLj]; rfl⟩
      refine horth_basis_lin b hbq_ne hbo _ _ hlin_AB hlin_T fun x => ?_
      have hA_on : ∀ m : Fin d, A (b m) =
          if m = i then -b j else if m = j then -b i else
          if m = k₁ then -b k₂ else if m = k₂ then -b k₁ else b m := fun m => by
        rw [hAeq, Perm.mul_apply]
        have hpol_w : QuadraticMap.polarBilin Q (b m) w =
            (if m = i then 2 * c₀ else 0) + (if m = j then 2 * c₀ else 0) +
            (if m = k₁ then 2 * c₀ else 0) + (if m = k₂ then 2 * c₀ else 0) := by
          simp only [w, map_add, LinearMap.add_apply]
          congr 1; congr 1; congr 1
          · by_cases hm : m = i <;> simp [hm, hpol_self, hbq i, hbo m i]
          · by_cases hm : m = j <;> simp [hm, hpol_self, hbq j, hbo m j]
          · by_cases hm : m = k₁ <;> simp [hm, hpol_self, hbq k₁, hbo m k₁]
          · by_cases hm : m = k₂ <;> simp [hm, hpol_self, hbq k₂, hbo m k₂]
        have hpol_w' : QuadraticMap.polarBilin Q (b m) w' =
            (if m = i then 2 * c₀ else 0) + (if m = j then 2 * c₀ else 0) -
            (if m = k₁ then 2 * c₀ else 0) - (if m = k₂ then 2 * c₀ else 0) := by
          simp only [w', map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
          congr 1; congr 1; congr 1
          · by_cases hm : m = i <;> simp [hm, hpol_self, hbq i, hbo m i]
          · by_cases hm : m = j <;> simp [hm, hpol_self, hbq j, hbo m j]
          · by_cases hm : m = k₁ <;> simp [hm, hpol_self, hbq k₁, hbo m k₁]
          · by_cases hm : m = k₂ <;> simp [hm, hpol_self, hbq k₂, hbo m k₂]
        have hww'_orth : QuadraticMap.polarBilin Q w' w = 0 := by
          have hp_i := hpol_self (b i); have hp_j := hpol_self (b j)
          have hp_k1 := hpol_self (b k₁); have hp_k2 := hpol_self (b k₂)
          simp only [w, w', map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
            hbo i j hij, hbo j i hij.symm, hbo i k₁ hk₁i.symm, hbo k₁ i hk₁i,
            hbo i k₂ hk₂i.symm, hbo k₂ i hk₂i, hbo j k₁ hk₁j.symm, hbo k₁ j hk₁j,
            hbo j k₂ hk₂j.symm, hbo k₂ j hk₂j, hbo k₁ k₂ hk₁₂, hbo k₂ k₁ hk₁₂.symm,
            hp_i, hp_j, hp_k1, hp_k2, hbq i, hbq j, hbq k₁, hbq k₂]; ring
        have hstep1 : orthRefl Q w' hQw'_ne (b m) =
            b m - (QuadraticMap.polarBilin Q (b m) w' / (4 * c₀)) • w' := by
          change b m - (QuadraticMap.polarBilin Q (b m) w' / Q w') • w' = _; rw [hQw']
        have hstep2 : orthRefl Q w hQw_ne (orthRefl Q w' hQw'_ne (b m)) =
            b m - (QuadraticMap.polarBilin Q (b m) w' / (4 * c₀)) • w' -
              (QuadraticMap.polarBilin Q (b m) w / (4 * c₀)) • w := by
          change (orthRefl Q w' hQw'_ne (b m)) -
            (QuadraticMap.polarBilin Q (orthRefl Q w' hQw'_ne (b m)) w / Q w) • w = _
          rw [hstep1, hQw]
          have hpol_sub : QuadraticMap.polarBilin Q
              (b m - (QuadraticMap.polarBilin Q (b m) w' / (4 * c₀)) • w') w =
              QuadraticMap.polarBilin Q (b m) w := by
            rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
              hww'_orth, mul_zero, sub_zero]
          rw [hpol_sub]
        rw [hstep2, hpol_w, hpol_w']
        have h4div : (2 * c₀) / (4 * c₀) = (2 : K)⁻¹ := by
          have : (4 : K) * c₀ = (2 * c₀) * 2 := by ring
          rw [this, div_mul_eq_div_div, div_self (mul_ne_zero h2 hc₀), one_div]
        have h4ndiv : (-(2 * c₀)) / (4 * c₀) = -((2 : K)⁻¹) := by
          rw [neg_div, h4div]
        have hhalf2 : (2 : K)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
        by_cases hm1 : m = i
        · subst hm1
          simp only [ite_eq_left_iff.2 (fun h => absurd rfl h), hij, hk₁i.symm, hk₂i.symm,
            ↓reduceIte, zero_add, add_zero, sub_zero, zero_div, zero_smul]
          rw [h4div]
          have hsum : (2 : K)⁻¹ • w' + (2 : K)⁻¹ • w = b m + b j := by
            rw [← smul_add]
            have hww : w' + w = (2 : K) • (b m + b j) := by
              dsimp only [w, w']; rw [two_smul]; abel
            rw [hww, smul_smul, hhalf2, one_smul]
          rw [sub_sub, hsum]; abel
        · by_cases hm2 : m = j
          · subst hm2
            simp only [hm1, ite_eq_left_iff.2 (fun h => absurd rfl h), hk₁j.symm, hk₂j.symm,
              ↓reduceIte, zero_add, add_zero, sub_zero, zero_div, zero_smul]
            rw [h4div]
            have hsum : (2 : K)⁻¹ • w' + (2 : K)⁻¹ • w = b i + b m := by
              rw [← smul_add]
              have hww : w' + w = (2 : K) • (b i + b m) := by
                dsimp only [w, w']; rw [two_smul]; abel
              rw [hww, smul_smul, hhalf2, one_smul]
            rw [sub_sub, hsum]; abel
          · by_cases hm3 : m = k₁
            · subst hm3
              simp only [hm1, hm2, ite_eq_left_iff.2 (fun h => absurd rfl h), hk₁₂,
                ↓reduceIte, zero_add, add_zero, sub_zero, zero_div, zero_smul, zero_sub]
              rw [h4ndiv, h4div, neg_smul, sub_neg_eq_add]
              have hdiff : (2 : K)⁻¹ • w' - (2 : K)⁻¹ • w = -(b m + b k₂) := by
                rw [← smul_sub]
                have hww : w' - w = (2 : K) • (-(b m + b k₂)) := by
                  dsimp only [w, w']; rw [two_smul]; abel
                rw [hww, smul_smul, hhalf2, one_smul]
              calc b m + (2 : K)⁻¹ • w' - (2 : K)⁻¹ • w
                  = b m + ((2 : K)⁻¹ • w' - (2 : K)⁻¹ • w) := by abel
                _ = b m + -(b m + b k₂) := by rw [hdiff]
                _ = -b k₂ := by abel
            · by_cases hm4 : m = k₂
              · subst hm4
                simp only [hm1, hm2, hm3, ite_eq_left_iff.2 (fun h => absurd rfl h),
                  ↓reduceIte, zero_add, add_zero, sub_zero, zero_div, zero_smul, zero_sub]
                rw [h4ndiv, h4div, neg_smul, sub_neg_eq_add]
                have hdiff : (2 : K)⁻¹ • w' - (2 : K)⁻¹ • w = -(b k₁ + b m) := by
                  rw [← smul_sub]
                  have hww : w' - w = (2 : K) • (-(b k₁ + b m)) := by
                    dsimp only [w, w']; rw [two_smul]; abel
                  rw [hww, smul_smul, hhalf2, one_smul]
                calc b m + (2 : K)⁻¹ • w' - (2 : K)⁻¹ • w
                    = b m + ((2 : K)⁻¹ • w' - (2 : K)⁻¹ • w) := by abel
                  _ = b m + -(b k₁ + b m) := by rw [hdiff]
                  _ = -b k₁ := by abel
              · simp [hm1, hm2, hm3, hm4]
      have hA_neg : ∀ m : Fin d, A (-b m) = -A (b m) := by
        intro m; obtain ⟨LA, hLA⟩ := hlin_A; rw [hLA]; exact LA.map_neg (b m)
      have hA_inv : A⁻¹ = A := by
        refine inv_eq_of_mul_eq_one_right (horth_basis_lin b hbq_ne hbo _ 1
          (by obtain ⟨LA, hLA⟩ := hlin_A; exact ⟨LA.trans LA, by rw [hLA]; rfl⟩)
          ⟨LinearEquiv.refl K V, rfl⟩ fun m => ?_)
        rw [Perm.mul_apply, hA_on m]
        by_cases h1 : m = i
        · subst h1; simp [hA_neg, hA_on, hij, hij.symm]
        · by_cases h2' : m = j
          · subst h2'; simp [hA_neg, hA_on, h1, hij.symm]
          · by_cases h3 : m = k₁
            · subst h3
              simp [hA_neg, hA_on, hk₁i, hk₁j, hk₂i, hk₂j, hk₁₂, hk₁₂.symm]
            · by_cases h4 : m = k₂
              · subst h4
                simp [hA_neg, hA_on, hk₁i, hk₁j, hk₂i, hk₂j, hk₁₂, hk₁₂.symm]
              · simp [h1, h2', h3, h4, hA_on]
      have hB_on : ∀ m : Fin d, B_r (b m) =
          if m = i then -b i else if m = k₃ then -b k₃ else b m := fun m => by
        rw [hBeq, Perm.mul_apply, hrefl_on hbq_ne hbo k₃ m]
        by_cases hmk : m = k₃
        · rw [if_pos hmk, hmk]
          have hneg_i : orthRefl Q (b i) (hbq_ne i) (-b k₃) = -orthRefl Q (b i) (hbq_ne i) (b k₃) := by
            obtain ⟨Li, hLi⟩ := horthRefl_lin (hbq_ne i); rw [hLi]; exact Li.map_neg _
          rw [hneg_i, hrefl_on hbq_ne hbo i k₃, if_neg hk₃i, if_neg hk₃i, if_pos rfl]
        · rw [if_neg hmk, hrefl_on hbq_ne hbo i m]
          by_cases hmi : m = i
          · subst hmi; simp
          · rw [if_neg hmi, if_neg hmi, if_neg hmk]
      have hB_neg : ∀ m : Fin d, B_r (-b m) = -B_r (b m) := by
        intro m; obtain ⟨LB, hLB⟩ := hlin_B; rw [hLB]; exact LB.map_neg (b m)
      have hB_inv : B_r⁻¹ = B_r := by
        refine inv_eq_of_mul_eq_one_right (horth_basis_lin b hbq_ne hbo _ 1
          (by obtain ⟨LB, hLB⟩ := hlin_B; exact ⟨LB.trans LB, by rw [hLB]; rfl⟩)
          ⟨LinearEquiv.refl K V, rfl⟩ fun m => ?_)
        rw [Perm.mul_apply, hB_on m]
        by_cases h1 : m = i
        · subst h1; simp [hB_neg, hB_on, hk₃i.symm]
        · by_cases h2' : m = k₃
          · subst h2'; simp [hB_neg, hB_on, hk₃i]
          · simp [h1, h2', hB_on]
      have hT_on : ∀ m : Fin d, T (b m) =
          if m = i then -b i else if m = j then -b j else b m := fun m => by
        rw [hTeq, Perm.mul_apply, hrefl_on hbq_ne hbo j m]
        by_cases hmj : m = j
        · rw [if_pos hmj, hmj]
          have hneg_i : orthRefl Q (b i) (hbq_ne i) (-b j) = -orthRefl Q (b i) (hbq_ne i) (b j) := by
            obtain ⟨Li, hLi⟩ := horthRefl_lin (hbq_ne i); rw [hLi]; exact Li.map_neg _
          rw [hneg_i, hrefl_on hbq_ne hbo i j, if_neg hij.symm, if_neg hij.symm, if_pos rfl]
        · rw [if_neg hmj, hrefl_on hbq_ne hbo i m]
          by_cases hmi : m = i
          · subst hmi; simp
          · rw [if_neg hmi, if_neg hmi, if_neg hmj]
      rw [commutatorElement_def, hA_inv, hB_inv]
      simp only [Perm.mul_apply, hT_on x]
      by_cases hx1 : x = i
      · subst hx1
        simp [hB_on, hA_neg, hA_on, hB_neg, hij, hij.symm, hk₃i.symm, hk₃j.symm]
      · by_cases hx2 : x = j
        · subst hx2
          simp [hB_on, hA_neg, hA_on, hB_neg, hx1, hij.symm, hk₃i.symm, hk₃j.symm]
        · by_cases hx3 : x = k₁
          · subst hx3
            simp [hB_on, hA_neg, hA_on, hB_neg, hx1, hx2, hk₁i, hk₁j, hk₁₃, hk₂i, hk₂j, hk₂₃,
              hk₁₂.symm]
          · by_cases hx4 : x = k₂
            · subst hx4
              simp [hB_on, hA_neg, hA_on, hB_neg, hx1, hx2, hx3, hk₂i, hk₂j, hk₂₃,
                hk₁i, hk₁j, hk₁₃, hk₁₂]
            · by_cases hx5 : x = k₃
              · subst hx5
                simp [hB_on, hA_neg, hA_on, hB_neg, hk₃i, hk₃j, hk₁₃.symm, hk₂₃.symm]
              · simp [hB_on, hA_on, hx1, hx2, hx3, hx4, hx5]
    rw [hTeq] at hAB_comm
    rw [← hAB_comm]
    exact Subgroup.commutator_mem_commutator hA_mem hB_mem
  rw [← hprod_full b hbq_ne hbo]
  have hind : ∀ k (hk : 2 * k ≤ d), prod_pair b hbq_ne k hk ∈ ⁅Ω, Ω⁆ := by
    intro k
    induction k with
    | zero => intro _; exact Subgroup.one_mem _
    | succ k ihk =>
      intro hk
      have hstep : pairStep b hbq_ne k hk ∈ ⁅Ω, Ω⁆ :=
        hpair_comm ⟨2 * k, by omega⟩ ⟨2 * k + 1, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega))
      exact Subgroup.mul_mem _ (ihk (by omega)) hstep
  exact hind m (by omega)

/-- For `1 ≤ e`, `5 ≤ d`, `Ω(V, Q)` is perfect: `[Ω(V, Q), Ω(V, Q)] = Ω(V, Q)`. -/
theorem commutator_OmegaV_eq_self (hTrans : ClassicalPolarGeneration)
    {p : ℕ} [Fact p.Prime] {e d : ℕ} (he : 1 ≤ e) (hd : 5 ≤ d)
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    (hQn : (QuadraticMap.polarBilin Q).Nondegenerate) :
    ⁅OmegaV (GaloisField p e) (Fin d → GaloisField p e) Q,
      OmegaV (GaloisField p e) (Fin d → GaloisField p e) Q⁆ =
      OmegaV (GaloisField p e) (Fin d → GaloisField p e) Q := by
  classical
  let K := GaloisField p e
  let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  let Ω := OmegaV K V Q
  have hOrth := hTrans.2 p e d Q he hd hQn
  have hSimp : IsSimpleGroup (POmega K V Q) := hOrth.2.2.1
  -- Step 1: `POmega K V Q` is nonabelian via transitivity on singular vectors and hyperbolic pairs
  have hnonab : ¬ ∀ x y : POmega K V Q, x * y = y * x := by
    intro hab
    obtain ⟨e₁, f₁, he₁0, hQe₁, hQf₁, hBef₁⟩ :=
      exists_hyperbolic_pair_quadratic Q hQn (by rw [Module.finrank_fin_fun]; omega)
    let W₁ : Submodule K V :=
      { carrier := {x | QuadraticMap.polarBilin Q e₁ x = 0 ∧ QuadraticMap.polarBilin Q f₁ x = 0}
        zero_mem' := ⟨map_zero _, map_zero _⟩
        add_mem' := fun ha hb => ⟨by simp [map_add, ha.1, hb.1], by simp [map_add, ha.2, hb.2]⟩
        smul_mem' := fun c _ ha => ⟨by simp [map_smul, ha.1], by simp [map_smul, ha.2]⟩ }
    have hsplit : ∀ x : V,
        x - (QuadraticMap.polarBilin Q f₁ x • e₁ + QuadraticMap.polarBilin Q e₁ x • f₁) ∈ W₁ :=
      fun x => by
        have hee : QuadraticMap.polarBilin Q e₁ e₁ = 0 := by
          rw [polarBilin_self' Q e₁, hQe₁, mul_zero]
        have hff : QuadraticMap.polarBilin Q f₁ f₁ = 0 := by
          rw [polarBilin_self' Q f₁, hQf₁, mul_zero]
        have hfe : QuadraticMap.polarBilin Q f₁ e₁ = 1 := by
          rw [polarBilin_symm', hBef₁]
        constructor
        · simp only [map_sub, map_add, map_smul, smul_eq_mul, hee, hBef₁]; ring
        · simp only [map_sub, map_add, map_smul, smul_eq_mul, hfe, hff]; ring
    let φ₁ : V ≃ₗ[K] (K × K) × W₁ :=
      { toFun := fun x =>
          ((QuadraticMap.polarBilin Q f₁ x, QuadraticMap.polarBilin Q e₁ x),
            ⟨x - (QuadraticMap.polarBilin Q f₁ x • e₁ + QuadraticMap.polarBilin Q e₁ x • f₁), hsplit x⟩)
        invFun := fun p => p.1.1 • e₁ + p.1.2 • f₁ + p.2.1
        left_inv := fun x => by simp
        right_inv := fun ⟨⟨a, b⟩, ⟨w, hwe, hwf⟩⟩ => by
          have hee : QuadraticMap.polarBilin Q e₁ e₁ = 0 := by
            rw [polarBilin_self' Q e₁, hQe₁, mul_zero]
          have hff : QuadraticMap.polarBilin Q f₁ f₁ = 0 := by
            rw [polarBilin_self' Q f₁, hQf₁, mul_zero]
          have hfe : QuadraticMap.polarBilin Q f₁ e₁ = 1 := by
            rw [polarBilin_symm', hBef₁]
          ext
          · simp [map_add, map_smul, smul_eq_mul, hfe, hff, hwf]
          · simp [map_add, map_smul, smul_eq_mul, hee, hBef₁, hwe]
          · simp [map_add, map_smul, smul_eq_mul, hfe, hff, hee, hBef₁, hwe, hwf]
        map_add' := fun x y => by
          refine Prod.ext (Prod.ext (map_add _ x y) (map_add _ x y)) (Subtype.ext ?_)
          change (x + y) - (QuadraticMap.polarBilin Q f₁ (x + y) • e₁ +
            QuadraticMap.polarBilin Q e₁ (x + y) • f₁) =
            (x - (QuadraticMap.polarBilin Q f₁ x • e₁ + QuadraticMap.polarBilin Q e₁ x • f₁)) +
            (y - (QuadraticMap.polarBilin Q f₁ y • e₁ + QuadraticMap.polarBilin Q e₁ y • f₁))
          simp only [map_add, add_smul]; module
        map_smul' := fun c x => by ext <;> simp [map_smul, smul_eq_mul, smul_smul, smul_add, smul_sub] <;> abel }
    have hW₁_dim : 3 ≤ Module.finrank K W₁ := by
      have h := φ₁.finrank_eq
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun] at h
      omega
    obtain ⟨e₂, he₂0, hQe₂⟩ := exists_ne_zero_quadratic_eq_zero (Q := Q.comp W₁.subtype) hW₁_dim
    have he₂0' : e₂.1 ≠ 0 := fun hz => he₂0 (Subtype.ext hz)
    have hQe₂' : Q e₂.1 = 0 := hQe₂
    have hQfe : Q (f₁ + e₂.1) = 0 := by
      rw [QuadraticMap.map_add Q, hQf₁, hQe₂', ← QuadraticMap.polarBilin_apply_apply Q,
        e₂.2.2]
      ring
    have hBef : QuadraticMap.polarBilin Q e₁ (f₁ + e₂.1) = 1 := by
      rw [map_add, hBef₁, e₂.2.1, add_zero]
    obtain ⟨g, hg, hge₁, hgf₁⟩ := hOrth.2.1 e₁ f₁ e₁ (f₁ + e₂.1) hQe₁ hQf₁ hBef₁ hQe₁ hQfe hBef
    have hf₁0 : f₁ ≠ 0 := fun hz => by rw [hz, map_zero] at hBef₁; exact one_ne_zero hBef₁.symm
    obtain ⟨k, hk, hke₁⟩ := hOrth.1 e₁ f₁ he₁0 hf₁0 hQe₁ hQf₁
    let hgΓ := GLV_le_GammaL K V (OmegaV_le_GLV K V Q hg)
    let hkΓ := GLV_le_GammaL K V (OmegaV_le_GLV K V Q hk)
    let pg : POmega K V Q := ⟨projHom K V ⟨g, hgΓ⟩, ⟨g, hg, fun v hv =>
      ⟨GammaL_apply_ne_zero ⟨g, hgΓ⟩ hv, projPerm_mk ⟨g, hgΓ⟩ v hv _⟩⟩⟩
    let pk : POmega K V Q := ⟨projHom K V ⟨k, hkΓ⟩, ⟨k, hk, fun v hv =>
      ⟨GammaL_apply_ne_zero ⟨k, hkΓ⟩ hv, projPerm_mk ⟨k, hkΓ⟩ v hv _⟩⟩⟩
    have hcomm := hab pg pk
    have hact_f₁ : (pg.1 * pk.1) (Projectivization.mk K e₁ he₁0) =
        (pk.1 * pg.1) (Projectivization.mk K e₁ he₁0) :=
      congrArg (fun p : POmega K V Q => p.1 (Projectivization.mk K e₁ he₁0)) hcomm
    have hpg_e₁ : pg.1 (Projectivization.mk K e₁ he₁0) = Projectivization.mk K e₁ he₁0 := by
      change projPerm ⟨g, hgΓ⟩ (Projectivization.mk K e₁ he₁0) = _
      rw [projPerm_mk ⟨g, hgΓ⟩ e₁ he₁0 (GammaL_apply_ne_zero ⟨g, hgΓ⟩ he₁0)]
      exact mk_congr _ _ hge₁
    have hpk_e₁ : pk.1 (Projectivization.mk K e₁ he₁0) = Projectivization.mk K f₁ hf₁0 := by
      change projPerm ⟨k, hkΓ⟩ (Projectivization.mk K e₁ he₁0) = _
      rw [projPerm_mk ⟨k, hkΓ⟩ e₁ he₁0 (GammaL_apply_ne_zero ⟨k, hkΓ⟩ he₁0)]
      exact mk_congr _ _ hke₁
    rw [Perm.mul_apply, Perm.mul_apply, hpk_e₁, hpg_e₁, hpk_e₁] at hact_f₁
    have hpg_f₁ : pg.1 (Projectivization.mk K f₁ hf₁0) = Projectivization.mk K f₁ hf₁0 := hact_f₁
    have hgf₁_mk : pg.1 (Projectivization.mk K f₁ hf₁0) =
        Projectivization.mk K (f₁ + e₂.1) (fun hz => hf₁0 (by
          have : QuadraticMap.polarBilin Q e₁ (f₁ + e₂.1) = 0 := by rw [hz, map_zero]
          rw [hBef] at this; exact absurd this one_ne_zero)) := by
      change projPerm ⟨g, hgΓ⟩ (Projectivization.mk K f₁ hf₁0) = _
      rw [projPerm_mk ⟨g, hgΓ⟩ f₁ hf₁0 (GammaL_apply_ne_zero ⟨g, hgΓ⟩ hf₁0)]
      exact mk_congr _ _ hgf₁
    rw [hgf₁_mk] at hpg_f₁
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K (f₁ + e₂.1) f₁ _ hf₁0).1 hpg_f₁
    have he₂_sc : e₂.1 = (c - 1) • f₁ := by
      rw [sub_smul, one_smul, hc]; abel
    have hc1 : QuadraticMap.polarBilin Q e₁ e₂.1 = (c - 1) * QuadraticMap.polarBilin Q e₁ f₁ := by
      rw [he₂_sc, map_smul, smul_eq_mul]
    rw [e₂.2.1, hBef₁, mul_one] at hc1
    rw [← hc1, zero_smul] at he₂_sc
    exact he₂0' he₂_sc
  -- Step 2: `POmega` simple + nonabelian => `[POmega, POmega] = POmega`
  have hPΩ_comm : ⁅(⊤ : Subgroup (POmega K V Q)), (⊤ : Subgroup (POmega K V Q))⁆ =
      (⊤ : Subgroup (POmega K V Q)) := by
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_left
      fun hbot => hnonab fun x y => ?_
    have hc : ⁅x, y⁆ = (1 : POmega K V Q) := by
      rw [← Subgroup.mem_bot, ← hbot]
      exact Subgroup.commutator_mem_commutator trivial trivial
    rw [commutatorElement_def] at hc
    exact eq_of_mul_inv_eq_one (by rw [← hc]; group)
  -- Step 3: Every `g ∈ Ω` decomposes as `c * h` with `h ∈ [Ω, Ω]` and `c ∈ Ω ∩ scalars`
  have hΩ_split : ∀ g ∈ Ω, ∃ h ∈ ⁅Ω, Ω⁆, ∃ c : Kˣ, g * h⁻¹ = (scalarHom K V c : Perm V) := by
    intro g hg
    let π : Ω →* POmega K V Q :=
      { toFun := fun x => ⟨projHom K V ⟨x.1, GLV_le_GammaL K V (OmegaV_le_GLV K V Q x.2)⟩,
          ⟨x.1, x.2, fun v hv =>
            ⟨GammaL_apply_ne_zero ⟨x.1, GLV_le_GammaL K V (OmegaV_le_GLV K V Q x.2)⟩ hv,
              projPerm_mk ⟨x.1, GLV_le_GammaL K V (OmegaV_le_GLV K V Q x.2)⟩ v hv _⟩⟩⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun a b => Subtype.ext (by
          change projHom K V ⟨a.1 * b.1, _⟩ = projHom K V ⟨a.1, _⟩ * projHom K V ⟨b.1, _⟩
          rw [← map_mul]; rfl) }
    have hπ_surj : Function.Surjective π := by
      rintro ⟨p, ⟨x, hx, hp⟩⟩
      refine ⟨⟨x, hx⟩, Subtype.ext (Equiv.ext fun q => ?_)⟩
      refine Projectivization.ind (fun v hv => ?_) q
      obtain ⟨hv', hq⟩ := hp v hv
      let hxΓ := GLV_le_GammaL K V (OmegaV_le_GLV K V Q hx)
      exact (projPerm_mk ⟨x, hxΓ⟩ v hv (GammaL_apply_ne_zero ⟨x, hxΓ⟩ hv)).trans
        ((mk_congr _ _ rfl).trans hq.symm)
    have hmap_top : Subgroup.map π ⁅(⊤ : Subgroup Ω), ⊤⁆ = ⊤ := by
      rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective π hπ_surj, hPΩ_comm]
    have hmem : π ⟨g, hg⟩ ∈ Subgroup.map π ⁅(⊤ : Subgroup Ω), ⊤⁆ := by rw [hmap_top]; trivial
    obtain ⟨h, hh, hπh⟩ := hmem
    have hker : h.1⁻¹ * g ∈ (GammaL K V) ∧ ⟨h.1⁻¹ * g, GLV_le_GammaL K V (OmegaV_le_GLV K V Q
        (Ω.mul_mem (Ω.inv_mem h.2) hg))⟩ ∈ (projHom K V).ker := by
      refine ⟨GLV_le_GammaL K V (OmegaV_le_GLV K V Q (Ω.mul_mem (Ω.inv_mem h.2) hg)), ?_⟩
      change projHom K V ⟨h.1⁻¹ * g, _⟩ = 1
      have hproj_eq : projHom K V ⟨h.1, GLV_le_GammaL K V (OmegaV_le_GLV K V Q h.2)⟩ =
          projHom K V ⟨g, GLV_le_GammaL K V (OmegaV_le_GLV K V Q hg)⟩ :=
        congrArg Subtype.val hπh
      have hdiff : (⟨h.1, GLV_le_GammaL K V (OmegaV_le_GLV K V Q h.2)⟩ : GammaL K V)⁻¹ *
          ⟨g, GLV_le_GammaL K V (OmegaV_le_GLV K V Q hg)⟩ = ⟨h.1⁻¹ * g, _⟩ := rfl
      rw [← hdiff, map_mul, map_inv, hproj_eq, inv_mul_cancel]
    have hker' := hker.2
    rw [gammaL_ker_projHom_eq_scalars (K := K) (V := V) (by rw [Module.finrank_fin_fun]; omega)] at hker'
    obtain ⟨c, hc⟩ := hker'
    have htop_map : Subgroup.map Ω.subtype (⊤ : Subgroup Ω) = Ω := by ext x; simp
    have hmap_eq : Subgroup.map Ω.subtype ⁅(⊤ : Subgroup Ω), ⊤⁆ = ⁅Ω, Ω⁆ := by
      rw [Subgroup.map_commutator, htop_map]
    have hh_comm : h.1 ∈ ⁅Ω, Ω⁆ := by
      rw [← hmap_eq]
      exact ⟨h, hh, rfl⟩
    have hinv_eq : h.1⁻¹ * g = (scalarHom K V c : Perm V) :=
      (congrArg (fun z : GammaL K V => (z : Perm V)) hc).symm
    have hcomm_sc : (scalarHom K V c : Perm V) * h.1 = h.1 * (scalarHom K V c : Perm V) := by
      obtain ⟨L, hL⟩ := OmegaV_le_GLV K V Q h.2
      rw [← hL]
      refine Equiv.ext fun x => ?_
      change (c : K) • L x = L ((c : K) • x)
      exact (L.map_smul (c : K) x).symm
    refine ⟨h.1, hh_comm, c, ?_⟩
    calc g * h.1⁻¹ = h.1 * (h.1⁻¹ * g) * h.1⁻¹ := by group
      _ = (h.1 * (scalarHom K V c : Perm V)) * h.1⁻¹ := by rw [hinv_eq]
      _ = ((scalarHom K V c : Perm V) * h.1) * h.1⁻¹ := by rw [hcomm_sc]
      _ = (scalarHom K V c : Perm V) := mul_inv_cancel_right _ _
  refine le_antisymm (subgroup_commutator_self_le Ω) ?_
  intro g hg
  obtain ⟨h, hh, c, hgh⟩ := hΩ_split g hg
  have hsc_mem : (scalarHom K V c : Perm V) ∈ Ω := by
    rw [← hgh]
    exact Ω.mul_mem hg (Ω.inv_mem (subgroup_commutator_self_le Ω hh))
  have hle_SO : Ω ≤ SOV K V Q := subgroup_commutator_self_le (SOV K V Q)
  have hsc_SO : (scalarHom K V c : Perm V) ∈ SOV K V Q := hle_SO hsc_mem
  have hc2 : (c : K) ^ 2 = 1 := by
    obtain ⟨L, hL, hLQ⟩ := hsc_SO.1
    have hx0 : ∃ x : V, Q x ≠ 0 := by
      by_contra h0; push Not at h0
      have hpol0 : ∀ x y : V, QuadraticMap.polarBilin Q x y = 0 := fun x y => by
        have hp : QuadraticMap.polarBilin Q x y = Q (x + y) - Q x - Q y := by
          have h1 := QuadraticMap.map_add Q x y
          rw [← QuadraticMap.polarBilin_apply_apply Q] at h1
          rw [h1]; ring
        rw [hp, h0 (x + y), h0 x, h0 y, sub_zero, sub_zero]
      obtain ⟨e, he0⟩ := exists_ne (0 : V)
      exact he0 (hQn.1 e fun y => hpol0 e y)
    obtain ⟨x₀, hx₀⟩ := hx0
    have hL_eval : L x₀ = (c : K) • x₀ := by
      have := congrArg (fun p : Perm V => p x₀) hL
      exact this.symm
    have hqx := hLQ x₀
    rw [hL_eval, QuadraticMap.map_smul Q, smul_eq_mul] at hqx
    have hmul : ((c : K) * (c : K)) * Q x₀ = 1 * Q x₀ := by simpa [mul_assoc] using hqx
    have hsq := mul_right_cancel₀ hx₀ hmul
    rw [sq]; exact hsq
  by_cases hp2 : p = 2
  · have hchar2 : (2 : K) = 0 := by subst hp2; exact CharP.cast_eq_zero K 2
    have hsub : ((c : K) - 1) ^ 2 = 0 := by
      calc ((c : K) - 1) ^ 2 = (c : K) ^ 2 - 2 * (c : K) + 1 := by ring
        _ = 1 - 0 * (c : K) + 1 := by rw [hc2, hchar2]
        _ = (2 : K) := by ring
        _ = 0 := hchar2
    have hc1 : c = 1 := Units.ext (sub_eq_zero.1 (sq_eq_zero_iff.1 hsub))
    subst hc1
    have hgh1 : g * h⁻¹ = 1 := by rw [hgh, map_one]; rfl
    rwa [eq_of_mul_inv_eq_one hgh1]
  · rcases sq_eq_one_iff.1 hc2 with hc1 | hcn1
    · have hc1' : c = 1 := Units.ext hc1
      subst hc1'
      have hgh1 : g * h⁻¹ = 1 := by rw [hgh, map_one]; rfl
      rwa [eq_of_mul_inv_eq_one hgh1]
    · have hcn1' : c = -1 := Units.ext hcn1
      have hneg_det : ((-1 : K) ^ d) = 1 := by
        obtain ⟨L, hLdet, hLperm⟩ := hsc_SO.2
        have hLeq : L = LinearEquiv.smulOfUnit c := LinearEquiv.ext fun x =>
          congrArg (fun p : Perm V => p x) hLperm
        rw [hLeq, SetLike.mem_coe, MonoidHom.mem_ker] at hLdet
        have hdet : LinearMap.det ((LinearEquiv.smulOfUnit c).toLinearMap : V →ₗ[K] V) = 1 := by
          have := Units.ext_iff.1 hLdet
          simpa using this
        have hsm_det : ((LinearEquiv.smulOfUnit c).toLinearMap : V →ₗ[K] V) =
            (c : K) • (LinearMap.id : V →ₗ[K] V) :=
          LinearMap.ext fun _ => rfl
        rw [hsm_det, LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun, mul_one,
          hcn1] at hdet
        exact hdet
      by_cases heven : Even d
      · have hneg_perm : (⟨fun x => -x, fun x => -x, neg_neg, neg_neg⟩ : Perm V) =
            (scalarHom K V c : Perm V) := Equiv.ext fun x => by
          change -x = (c : K) • x
          rw [hcn1, neg_one_smul]
        have hneg_mem : (⟨fun x => -x, fun x => -x, neg_neg, neg_neg⟩ : Perm V) ∈ Ω := by
          rw [hneg_perm]; exact hsc_mem
        have hneg_comm := negPerm_mem_commutator_OmegaV he (by
          obtain ⟨m, hm⟩ := heven; omega) heven hp2 Q hQn (hOrth.2.2.2.2.2 hp2 |>.2.2) hneg_mem
        rw [hneg_perm, ← hgh] at hneg_comm
        have hg_eq : g = (g * h⁻¹) * h := (inv_mul_cancel_right g h).symm
        rw [hg_eq]
        exact Subgroup.mul_mem _ hneg_comm hh
      · rw [Nat.not_even_iff_odd] at heven
        rw [heven.neg_one_pow] at hneg_det
        have h2zero : (2 : K) = 0 := by
          calc (2 : K) = 1 - (-1) := by ring
            _ = 1 - 1 := by rw [hneg_det]
            _ = 0 := sub_self 1
        have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).1 (by simpa using h2zero)
        exact absurd ((Nat.dvd_prime Nat.prime_two).1 hdvd |>.resolve_left
          (Fact.out : p.Prime).ne_one) hp2

/-- For `5 ≤ c`, the alternating group `A_c` is perfect: `[A_c, A_c] = A_c`. -/
theorem commutator_alternating_eq_top {c : ℕ} (hc : 5 ≤ c) :
    ⁅(⊤ : Subgroup (alternatingGroup (Fin c))), (⊤ : Subgroup (alternatingGroup (Fin c)))⁆ =
      (⊤ : Subgroup (alternatingGroup (Fin c))) := by
  rw [eq_top_iff]
  nth_rw 1 [← alternatingGroup.closure_isThreeCycles_eq_top]
  rw [Subgroup.closure_le]
  let i₀ : Fin c := ⟨0, by omega⟩
  let i₁ : Fin c := ⟨1, by omega⟩
  let i₂ : Fin c := ⟨2, by omega⟩
  let i₃ : Fin c := ⟨3, by omega⟩
  let i₄ : Fin c := ⟨4, by omega⟩
  have h01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  have h02 : i₀ ≠ i₂ := Fin.ne_of_val_ne (by simp [i₀, i₂])
  have h03 : i₀ ≠ i₃ := Fin.ne_of_val_ne (by simp [i₀, i₃])
  have h04 : i₀ ≠ i₄ := Fin.ne_of_val_ne (by simp [i₀, i₄])
  have h12 : i₁ ≠ i₂ := Fin.ne_of_val_ne (by simp [i₁, i₂])
  have h13 : i₁ ≠ i₃ := Fin.ne_of_val_ne (by simp [i₁, i₃])
  have h24 : i₂ ≠ i₄ := Fin.ne_of_val_ne (by simp [i₂, i₄])
  have h14 : i₁ ≠ i₄ := Fin.ne_of_val_ne (by simp [i₁, i₄])
  have h23 : i₂ ≠ i₃ := Fin.ne_of_val_ne (by simp [i₂, i₃])
  have h34 : i₃ ≠ i₄ := Fin.ne_of_val_ne (by simp [i₃, i₄])
  let σ₁_perm : Perm (Fin c) := Equiv.swap i₀ i₃ * Equiv.swap i₀ i₁
  let σ₂_perm : Perm (Fin c) := Equiv.swap i₀ i₄ * Equiv.swap i₀ i₂
  let σ₃_perm : Perm (Fin c) := Equiv.swap i₀ i₂ * Equiv.swap i₀ i₁
  have h3_1 : σ₁_perm.IsThreeCycle := Equiv.Perm.isThreeCycle_swap_mul_swap_same h03 h01 h13.symm
  have h3_2 : σ₂_perm.IsThreeCycle := Equiv.Perm.isThreeCycle_swap_mul_swap_same h04 h02 h24.symm
  have h3_3 : σ₃_perm.IsThreeCycle := Equiv.Perm.isThreeCycle_swap_mul_swap_same h02 h01 h12.symm
  let σ₁ : alternatingGroup (Fin c) := ⟨σ₁_perm, h3_1.mem_alternatingGroup⟩
  let σ₂ : alternatingGroup (Fin c) := ⟨σ₂_perm, h3_2.mem_alternatingGroup⟩
  let σ₃ : alternatingGroup (Fin c) := ⟨σ₃_perm, h3_3.mem_alternatingGroup⟩
  have hcomm_eq : ⁅σ₁, σ₂⁆ = σ₃ := by
    apply Subtype.ext
    change σ₁_perm * σ₂_perm * σ₁_perm⁻¹ * σ₂_perm⁻¹ = σ₃_perm
    have hinv1 : σ₁_perm⁻¹ = Equiv.swap i₀ i₁ * Equiv.swap i₀ i₃ := by simp [σ₁_perm]
    have hinv2 : σ₂_perm⁻¹ = Equiv.swap i₀ i₂ * Equiv.swap i₀ i₄ := by simp [σ₂_perm]
    rw [hinv1, hinv2]
    have hs : ∀ {a b y : Fin c}, y ≠ a → y ≠ b → Equiv.swap a b y = y :=
      fun h1 h2 => Equiv.swap_apply_of_ne_of_ne h1 h2
    have s2i_0 : (Equiv.swap i₀ i₂ * Equiv.swap i₀ i₄) i₀ = i₄ := by
      rw [Perm.mul_apply, Equiv.swap_apply_left, hs h04.symm h24.symm]
    have s2i_1 : (Equiv.swap i₀ i₂ * Equiv.swap i₀ i₄) i₁ = i₁ := by
      rw [Perm.mul_apply, hs h01.symm h14, hs h01.symm h12]
    have s2i_2 : (Equiv.swap i₀ i₂ * Equiv.swap i₀ i₄) i₂ = i₀ := by
      rw [Perm.mul_apply, hs h02.symm h24, Equiv.swap_apply_right]
    have s2i_3 : (Equiv.swap i₀ i₂ * Equiv.swap i₀ i₄) i₃ = i₃ := by
      rw [Perm.mul_apply, hs h03.symm h34, hs h03.symm h23.symm]
    have s2i_4 : (Equiv.swap i₀ i₂ * Equiv.swap i₀ i₄) i₄ = i₂ := by
      rw [Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
    have s1i_0 : (Equiv.swap i₀ i₁ * Equiv.swap i₀ i₃) i₀ = i₃ := by
      rw [Perm.mul_apply, Equiv.swap_apply_left, hs h03.symm h13.symm]
    have s1i_1 : (Equiv.swap i₀ i₁ * Equiv.swap i₀ i₃) i₁ = i₀ := by
      rw [Perm.mul_apply, hs h01.symm h13, Equiv.swap_apply_right]
    have s1i_2 : (Equiv.swap i₀ i₁ * Equiv.swap i₀ i₃) i₂ = i₂ := by
      rw [Perm.mul_apply, hs h02.symm h23, hs h02.symm h12.symm]
    have s1i_3 : (Equiv.swap i₀ i₁ * Equiv.swap i₀ i₃) i₃ = i₁ := by
      rw [Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
    have s1i_4 : (Equiv.swap i₀ i₁ * Equiv.swap i₀ i₃) i₄ = i₄ := by
      rw [Perm.mul_apply, hs h04.symm h34.symm, hs h04.symm h14.symm]
    have s2_0 : (Equiv.swap i₀ i₄ * Equiv.swap i₀ i₂) i₀ = i₂ := by
      rw [Perm.mul_apply, Equiv.swap_apply_left, hs h02.symm h24]
    have s2_1 : (Equiv.swap i₀ i₄ * Equiv.swap i₀ i₂) i₁ = i₁ := by
      rw [Perm.mul_apply, hs h01.symm h12, hs h01.symm h14]
    have s2_2 : (Equiv.swap i₀ i₄ * Equiv.swap i₀ i₂) i₂ = i₄ := by
      rw [Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
    have s2_3 : (Equiv.swap i₀ i₄ * Equiv.swap i₀ i₂) i₃ = i₃ := by
      rw [Perm.mul_apply, hs h03.symm h23.symm, hs h03.symm h34]
    have s2_4 : (Equiv.swap i₀ i₄ * Equiv.swap i₀ i₂) i₄ = i₀ := by
      rw [Perm.mul_apply, hs h04.symm h24.symm, Equiv.swap_apply_right]
    have s1_0 : (Equiv.swap i₀ i₃ * Equiv.swap i₀ i₁) i₀ = i₁ := by
      rw [Perm.mul_apply, Equiv.swap_apply_left, hs h01.symm h13]
    have s1_1 : (Equiv.swap i₀ i₃ * Equiv.swap i₀ i₁) i₁ = i₃ := by
      rw [Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
    have s1_2 : (Equiv.swap i₀ i₃ * Equiv.swap i₀ i₁) i₂ = i₂ := by
      rw [Perm.mul_apply, hs h02.symm h12.symm, hs h02.symm h23]
    have s1_3 : (Equiv.swap i₀ i₃ * Equiv.swap i₀ i₁) i₃ = i₀ := by
      rw [Perm.mul_apply, hs h03.symm h13.symm, Equiv.swap_apply_right]
    have s1_4 : (Equiv.swap i₀ i₃ * Equiv.swap i₀ i₁) i₄ = i₄ := by
      rw [Perm.mul_apply, hs h04.symm h14.symm, hs h04.symm h34.symm]
    have s3_0 : (Equiv.swap i₀ i₂ * Equiv.swap i₀ i₁) i₀ = i₁ := by
      rw [Perm.mul_apply, Equiv.swap_apply_left, hs h01.symm h12]
    have s3_1 : (Equiv.swap i₀ i₂ * Equiv.swap i₀ i₁) i₁ = i₂ := by
      rw [Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
    have s3_2 : (Equiv.swap i₀ i₂ * Equiv.swap i₀ i₁) i₂ = i₀ := by
      rw [Perm.mul_apply, hs h02.symm h12.symm, Equiv.swap_apply_right]
    have s3_3 : (Equiv.swap i₀ i₂ * Equiv.swap i₀ i₁) i₃ = i₃ := by
      rw [Perm.mul_apply, hs h03.symm h13.symm, hs h03.symm h23.symm]
    have s3_4 : (Equiv.swap i₀ i₂ * Equiv.swap i₀ i₁) i₄ = i₄ := by
      rw [Perm.mul_apply, hs h04.symm h14.symm, hs h04.symm h24.symm]
    refine Equiv.ext fun x => ?_
    rw [Perm.mul_apply, Perm.mul_apply, Perm.mul_apply]
    by_cases hx0 : x = i₀
    · subst hx0; dsimp only [σ₁_perm, σ₂_perm, σ₃_perm]; rw [s2i_0, s1i_4, s2_4, s1_0, s3_0]
    · by_cases hx1 : x = i₁
      · subst hx1; dsimp only [σ₁_perm, σ₂_perm, σ₃_perm]; rw [s2i_1, s1i_1, s2_0, s1_2, s3_1]
      · by_cases hx2 : x = i₂
        · subst hx2; dsimp only [σ₁_perm, σ₂_perm, σ₃_perm]; rw [s2i_2, s1i_0, s2_3, s1_3, s3_2]
        · by_cases hx3 : x = i₃
          · subst hx3; dsimp only [σ₁_perm, σ₂_perm, σ₃_perm]; rw [s2i_3, s1i_3, s2_1, s1_1, s3_3]
          · by_cases hx4 : x = i₄
            · subst hx4; dsimp only [σ₁_perm, σ₂_perm, σ₃_perm]; rw [s2i_4, s1i_2, s2_2, s1_4, s3_4]
            · dsimp only [σ₁_perm, σ₂_perm, σ₃_perm]
              simp only [Perm.mul_apply, hs hx0 hx4, hs hx0 hx2, hs hx0 hx3, hs hx0 hx1]
  have hσ₃_mem : σ₃ ∈ ⁅(⊤ : Subgroup (alternatingGroup (Fin c))),
      (⊤ : Subgroup (alternatingGroup (Fin c)))⁆ := by
    rw [← hcomm_eq]
    exact Subgroup.commutator_mem_commutator trivial trivial
  intro τ hτ
  have hconj := alternatingGroup.isThreeCycle_isConj (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
    (show (σ₃ : Perm (Fin c)).IsThreeCycle from h3_3) hτ
  obtain ⟨u, hu⟩ := hconj
  have hnorm : (⁅(⊤ : Subgroup (alternatingGroup (Fin c))),
      (⊤ : Subgroup (alternatingGroup (Fin c)))⁆).Normal := inferInstance
  have hcoe : (u : alternatingGroup (Fin c)) * σ₃ * (u : alternatingGroup (Fin c))⁻¹ = τ :=
    (eq_mul_inv_iff_mul_eq.2 hu.eq.symm).symm
  rw [← hcoe]
  exact hnorm.conj_mem σ₃ hσ₃_mem (u : alternatingGroup (Fin c))

end PerfectionAndAlt

/-! ### Order bounds, base-field `ΓL = GL`, and `DeletedPermModule` normalizer (`c ≥ 7`) -/

section OrderAndClassS

/-- Over `𝔽_p = GaloisField p 1`, every semilinear map is linear: `ΓL(𝔽_p, V) = GL(𝔽_p, V)`. -/
theorem gammaL_basePrime_eq_GLV {p : ℕ} [Fact p.Prime] (V : Type*) [AddCommGroup V]
    [Module (GaloisField p 1) V] :
    GammaL (GaloisField p 1) V = GLV (GaloisField p 1) V := by
  refine le_antisymm ?_ (GLV_le_GammaL _ _)
  intro g hg
  rcases hg with ⟨σ, ha, hs⟩
  have hcard : Nat.card (GaloisField p 1 ≃+* GaloisField p 1) = 1 :=
    card_ringAut_galoisField p one_ne_zero
  let _ : Finite (GaloisField p 1 ≃+* GaloisField p 1) :=
    Finite.of_injective _ DFunLike.coe_injective
  let _ : Fintype (GaloisField p 1 ≃+* GaloisField p 1) :=
    Fintype.ofFinite _
  have hfc : Fintype.card (GaloisField p 1 ≃+* GaloisField p 1) ≤ 1 := by
    rw [Fintype.card_eq_nat_card]; exact hcard.le
  have hsub : Subsingleton (GaloisField p 1 ≃+* GaloisField p 1) :=
    Fintype.card_le_one_iff_subsingleton.1 hfc
  have hσ : σ = RingEquiv.refl (GaloisField p 1) := Subsingleton.elim σ _
  let L : V ≃ₗ[GaloisField p 1] V :=
    { toEquiv := g
      map_add' := ha
      map_smul' := fun c x => by
        simp only [RingHom.id_apply]
        change g (c • x) = c • g x
        rw [hs c x, hσ, RingEquiv.refl_apply] }
  exact ⟨L, rfl⟩

/-- For `1 ≤ f`, `f ≤ p ^ f - 1` whenever `p` is prime. -/
theorem le_prime_pow_sub_one {p f : ℕ} (hp : 2 ≤ p) (hf : 1 ≤ f) : f ≤ p ^ f - 1 := by
  have hpow : f + 1 ≤ p ^ f := by
    induction f, hf using Nat.le_induction with
    | base => simpa using hp
    | succ k hk ih =>
      rw [pow_succ]
      have h2k : 2 ≤ p ^ k := by
        calc 2 ≤ p := hp
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
      nlinarith
  omega

/-- For `1 ≤ f` and `2 ≤ d`, `|PΓL_d(𝔽_{p^f})| < (p^f)^(d^2)`. -/
theorem card_PGammaL_lt_pow {p f d : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd : 2 ≤ d) :
    Nat.card (PGammaL (GaloisField p f) (Fin d → GaloisField p f)) < (p ^ f) ^ (d * d) := by
  let K := GaloisField p f
  let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite _
  let _ : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  have hd_fin : 2 ≤ Module.finrank K V := by rw [Module.finrank_fin_fun]; exact hd
  have hlift := lift_PGammaL_card_and_proj (K := K) (V := V) hd_fin (H := PGammaL K V) le_rfl
  let G_lift : Subgroup (Perm V) :=
    ((PGammaL K V).comap (projHom K V)).map (GammaL K V).subtype
  have hG_le : G_lift ≤ GammaL K V := by
    intro g hg
    obtain ⟨x, -, rfl⟩ := Subgroup.mem_map.1 hg
    exact x.2
  have hcardG_le : Nat.card G_lift ≤ Nat.card (GammaL K V) := by
    refine Nat.card_le_card_of_injective (fun x => ⟨x.1, hG_le x.2⟩) ?_
    intro a b h
    exact Subtype.ext (congrArg (fun z : GammaL K V => (z : Perm V)) h)
  have hGamma := card_GammaL_le (p := p) (f := f) (d := d) hf (by omega)
  have hKcard : Fintype.card K = p ^ f := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p f (by omega)]
  have hKpos : 1 ≤ p ^ f - 1 := by
    have : 2 ≤ p ^ f := by
      calc 2 ≤ p := (Fact.out : p.Prime).two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ f := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hf
    omega
  have hmul_le : (p ^ f - 1) * Nat.card (PGammaL K V) ≤ f * ((p ^ f) ^ (d * d) - 1) := by
    calc (p ^ f - 1) * Nat.card (PGammaL K V)
        = Nat.card G_lift := by rw [← hKcard]; exact hlift.1.symm
      _ ≤ Nat.card (GammaL K V) := hcardG_le
      _ ≤ f * ((p ^ f) ^ (d * d) - 1) := hGamma
  have hf_le : f ≤ p ^ f - 1 := le_prime_pow_sub_one (Fact.out : p.Prime).two_le hf
  have hpow_pos : 1 ≤ (p ^ f) ^ (d * d) := Nat.one_le_pow _ _ (pow_pos (Fact.out : p.Prime).pos _)
  have hstrict : (p ^ f - 1) * Nat.card (PGammaL K V) < (p ^ f - 1) * (p ^ f) ^ (d * d) := by
    calc (p ^ f - 1) * Nat.card (PGammaL K V)
        ≤ f * ((p ^ f) ^ (d * d) - 1) := hmul_le
      _ ≤ (p ^ f - 1) * ((p ^ f) ^ (d * d) - 1) := Nat.mul_le_mul_right _ hf_le
      _ < (p ^ f - 1) * (p ^ f) ^ (d * d) := Nat.mul_lt_mul_of_pos_left (by omega) hKpos
  exact Nat.lt_of_mul_lt_mul_left hstrict

/-- For `1 ≤ f` and `1 ≤ d ≤ 7`, `|ΓL_d(𝔽_{p^f})| < (p^f)^(8 d)`. -/
theorem card_GammaL_lt_pow_eight {p f d : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd1 : 1 ≤ d) (hd7 : d ≤ 7) :
    Nat.card (GammaL (GaloisField p f) (Fin d → GaloisField p f)) < (p ^ f) ^ (8 * d) := by
  have hGamma := card_GammaL_le (p := p) (f := f) (d := d) hf hd1
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hf_lt : f < p ^ f := by
    have := le_prime_pow_sub_one hp2 hf
    have : 2 ≤ p ^ f := by
      calc 2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ f := Nat.pow_le_pow_right (by omega) hf
    omega
  have hpow_pos : 0 < (p ^ f) ^ (d * d) := pow_pos (pow_pos (Fact.out : p.Prime).pos f) _
  have hexp : d * d + 1 ≤ 8 * d := by nlinarith
  have hq1 : 1 ≤ p ^ f := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  calc Nat.card (GammaL (GaloisField p f) (Fin d → GaloisField p f))
      ≤ f * ((p ^ f) ^ (d * d) - 1) := hGamma
    _ ≤ f * (p ^ f) ^ (d * d) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ < (p ^ f) * (p ^ f) ^ (d * d) := Nat.mul_lt_mul_of_pos_right hf_lt hpow_pos
    _ = (p ^ f) ^ (d * d + 1) := by rw [← pow_succ']
    _ ≤ (p ^ f) ^ (8 * d) := Nat.pow_le_pow_right hq1 hexp

section DeletedPermNorm

private def vec_e (K : Type*) [Field K] (c : ℕ) (i j : Fin c) : sumZeroSubmodule K c :=
  ⟨fun k => (if k = i then (1 : K) else 0) - (if k = j then 1 else 0), by
    change ∑ k : Fin c, ((if k = i then (1 : K) else 0) - (if k = j then 1 else 0)) = 0
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp⟩

def mk_e (K : Type*) [Field K] (c : ℕ) (i j : Fin c) : DeletedPermModule K c :=
  Submodule.Quotient.mk (vec_e K c i j)

lemma mk_e_self (K : Type*) [Field K] (c : ℕ) (i : Fin c) :
    mk_e K c i i = 0 := by
  change Submodule.Quotient.mk (vec_e K c i i) = Submodule.Quotient.mk 0
  congr 1
  ext k
  simp [vec_e]

lemma mk_e_add_mk_e (K : Type*) [Field K] (c : ℕ) (i j k : Fin c) :
    mk_e K c i j + mk_e K c j k = mk_e K c i k := by
  change Submodule.Quotient.mk (vec_e K c i j + vec_e K c j k) = Submodule.Quotient.mk (vec_e K c i k)
  congr 1
  ext t
  change ((if t = i then (1 : K) else 0) - (if t = j then 1 else 0)) +
      ((if t = j then 1 else 0) - (if t = k then 1 else 0)) =
    (if t = i then 1 else 0) - (if t = k then 1 else 0)
  ring

lemma mk_e_swap (K : Type*) [Field K] (c : ℕ) (i j : Fin c) :
    mk_e K c j i = - mk_e K c i j := by
  rw [eq_neg_iff_add_eq_zero, mk_e_add_mk_e, mk_e_self]

lemma deletedPermLinear_mk_e (K : Type*) [Field K] (c : ℕ) (σ : Perm (Fin c))
    (i j : Fin c) :
    deletedPermLinear K c σ (mk_e K c i j) = mk_e K c (σ i) (σ j) := by
  change Submodule.Quotient.mk (sumZeroPermLinear K c σ (vec_e K c i j)) =
    Submodule.Quotient.mk (vec_e K c (σ i) (σ j))
  congr 1
  ext k
  change (vec_e K c i j).1 (σ⁻¹ k) = (vec_e K c (σ i) (σ j)).1 k
  simp only [vec_e, Perm.inv_eq_iff_eq]

private lemma val_eq_zero_of_mk_eq_zero {K : Type*} [Field K] {c : ℕ}
    {v : sumZeroSubmodule K c} {d₀ : Fin c} (hd₀ : v.1 d₀ = 0)
    (hmk : (Submodule.Quotient.mk v : DeletedPermModule K c) = 0) :
    v = 0 := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hmk
  rcases hmk with ⟨r, hr⟩
  have hr0 : r = 0 := by
    have := congrFun hr d₀
    simpa [hd₀] using this.symm
  ext k
  have := congrFun hr k
  simpa [hr0] using this

lemma mk_e_ne_zero {K : Type*} [Field K] {c : ℕ} (hc : 3 ≤ c) {i j : Fin c}
    (hij : i ≠ j) : mk_e K c i j ≠ 0 := by
  intro h0
  obtain ⟨d₀, hd₀i, hd₀j⟩ : ∃ d₀ : Fin c, d₀ ≠ i ∧ d₀ ≠ j := by
    have hlt : ({i, j} : Finset (Fin c)).card < (Finset.univ : Finset (Fin c)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (Finset.card_le_two (a := i) (b := j)).trans_lt (by omega)
    obtain ⟨d₀, -, hd₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨d₀, fun h => hd₀ (h ▸ Finset.mem_insert_self _ _),
      fun h => hd₀ (Finset.mem_insert_of_mem (Finset.mem_singleton.2 h))⟩
  have hv0 : (vec_e K c i j).1 d₀ = 0 := by simp [vec_e, hd₀i, hd₀j]
  have hzero := val_eq_zero_of_mk_eq_zero hv0 h0
  have hi := congrArg (fun z : sumZeroSubmodule K c => z.1 i) hzero
  simp [vec_e, hij] at hi

lemma span_mk_e_eq_top {K : Type*} [Field K] {c : ℕ} (hc : 1 ≤ c) :
    Submodule.span K { x : DeletedPermModule K c | ∃ i j : Fin c, x = mk_e K c i j } = ⊤ := by
  rw [eq_top_iff]
  intro q _
  induction q using Submodule.Quotient.induction_on with
  | H v =>
    let i₀ : Fin c := ⟨0, hc⟩
    have hv_sum : v = ∑ j : Fin c, v.1 j • vec_e K c j i₀ := by
      ext k
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      simp_rw [vec_e, mul_sub]
      rw [Finset.sum_sub_distrib]
      have h1 : (∑ j : Fin c, v.1 j * (if k = j then (1 : K) else 0)) = v.1 k := by
        rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj.symm])
          (fun hk => absurd (Finset.mem_univ k) hk)]
        simp
      have h2 : (∑ j : Fin c, v.1 j * (if k = i₀ then (1 : K) else 0)) = 0 := by
        rw [← Finset.sum_mul, v.2, zero_mul]
      rw [h1, h2, sub_zero]
    have hq_sum : (Submodule.Quotient.mk v : DeletedPermModule K c) =
        ∑ j : Fin c, v.1 j • mk_e K c j i₀ := by
      conv_lhs => rw [hv_sum]
      change ((constVecSubmodule K c).comap (sumZeroSubmodule K c).subtype).mkQ _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]; rfl
    rw [hq_sum]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, i₀, rfl⟩)

private noncomputable def diffMap (K : Type*) [Field K] (c : ℕ) (σ : Perm (Fin c)) :
    DeletedPermModule K c →ₗ[K] DeletedPermModule K c :=
  (deletedPermLinear K c σ).toLinearMap - LinearMap.id

private lemma diffMap_threeCycle_range {K : Type*} [Field K] {c : ℕ} (hc : 6 ≤ c)
    {τ : Perm (Fin c)} (hτ : τ.IsThreeCycle) :
    Module.finrank K (LinearMap.range (diffMap K c τ)) = 2 ∧
      ∀ a b : Fin c, a ≠ b →
        (mk_e K c a b ∈ LinearMap.range (diffMap K c τ) ↔ a ∈ τ.support ∧ b ∈ τ.support) := by
  classical
  have hsup : τ.support.card = 3 := hτ.card_support
  obtain ⟨s₁, s₂, s₃, hs12, hs13, hs23, hsup_eq⟩ := Finset.card_eq_three.1 hsup
  have hmem_s : ∀ i, i ∈ ({s₁, s₂, s₃} : Finset (Fin c)) ↔ i ∈ τ.support := by
    rw [hsup_eq]; exact fun _ => Iff.rfl
  have hlt_d0 : ({s₁, s₂, s₃} : Finset (Fin c)).card < (Finset.univ : Finset (Fin c)).card := by
    rw [Finset.card_univ, Fintype.card_fin, ← hsup_eq, hsup]; omega
  obtain ⟨d₀, -, hd₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_d0
  have hd₀_sup : d₀ ∉ τ.support := by rwa [← hmem_s]
  have hτ_d0 : τ d₀ = d₀ := Perm.notMem_support.1 hd₀_sup
  have hspan_le : Submodule.span K ({mk_e K c s₁ s₃, mk_e K c s₂ s₃} : Set (DeletedPermModule K c)) ≤
      LinearMap.range (diffMap K c τ) := by
    rw [Submodule.span_le]
    intro x hx
    have hτ_mem : ∀ i ∈ τ.support, τ i ∈ τ.support ∧ τ i ≠ i := fun i hi =>
      ⟨Perm.apply_mem_support.2 hi, Perm.mem_support.1 hi⟩
    have hτ_ne1 : τ s₁ ≠ s₁ := (hτ_mem s₁ ((hmem_s s₁).1 (by simp))).2
    have h_diff_in : ∀ i ∈ τ.support, mk_e K c (τ i) i ∈ LinearMap.range (diffMap K c τ) := by
      intro i _
      refine ⟨mk_e K c i d₀, ?_⟩
      change deletedPermLinear K c τ (mk_e K c i d₀) - mk_e K c i d₀ = mk_e K c (τ i) i
      rw [deletedPermLinear_mk_e, hτ_d0, sub_eq_add_neg, ← mk_e_swap, mk_e_add_mk_e]
    have h_pair_in : ∀ u v, u ∈ τ.support → v ∈ τ.support →
        mk_e K c u v ∈ LinearMap.range (diffMap K c τ) := by
      intro u v hu hv
      have ho : orderOf τ = 3 := hτ.orderOf
      have hτ3 : τ ^ 3 = 1 := ho ▸ pow_orderOf_eq_one τ
      have hτ_sq_ne : τ (τ s₁) ≠ s₁ := by
        intro h
        have hτs₁ : τ (τ (τ s₁)) = τ s₁ := by rw [h]
        have h3 : τ (τ (τ s₁)) = s₁ := by
          change (τ ^ 3) s₁ = s₁; rw [hτ3, Perm.one_apply]
        exact hτ_ne1 (h3.symm.trans hτs₁).symm
      have hτ_sq_ne2 : τ (τ s₁) ≠ τ s₁ := fun h => hτ_ne1 (τ.injective h)
      have h_all_eq : ({s₁, τ s₁, τ (τ s₁)} : Finset (Fin c)) = τ.support := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro z hz
          rcases Finset.mem_insert.1 hz with rfl | hz
          · exact (hmem_s _).1 (by simp)
          · rcases Finset.mem_insert.1 hz with rfl | hz
            · exact Perm.apply_mem_support.2 ((hmem_s _).1 (by simp))
            · rw [Finset.mem_singleton.1 hz]
              exact Perm.apply_mem_support.2 (Perm.apply_mem_support.2 ((hmem_s _).1 (by simp)))
        · rw [hsup, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hτ_sq_ne2.symm]
          · simp [hτ_ne1.symm, hτ_sq_ne.symm]
      have hgen : ∀ z ∈ τ.support, mk_e K c z s₁ ∈ LinearMap.range (diffMap K c τ) := by
        intro z hz
        rw [← h_all_eq] at hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · rw [mk_e_self]; exact Submodule.zero_mem _
        · rcases Finset.mem_insert.1 hz with rfl | hz
          · exact h_diff_in s₁ ((hmem_s _).1 (by simp))
          · rw [Finset.mem_singleton.1 hz]
            have h1 := h_diff_in s₁ ((hmem_s _).1 (by simp))
            have h2 := h_diff_in (τ s₁) (Perm.apply_mem_support.2 ((hmem_s _).1 (by simp)))
            have hadd := (LinearMap.range (diffMap K c τ)).add_mem h2 h1
            rwa [mk_e_add_mk_e] at hadd
      have hsub := (LinearMap.range (diffMap K c τ)).sub_mem (hgen u hu) (hgen v hv)
      rwa [sub_eq_add_neg, ← mk_e_swap, mk_e_add_mk_e] at hsub
    rcases hx with rfl | rfl
    · exact h_pair_in s₁ s₃ ((hmem_s _).1 (by simp)) ((hmem_s _).1 (by simp))
    · exact h_pair_in s₂ s₃ ((hmem_s _).1 (by simp)) ((hmem_s _).1 (by simp))
  have hle_span : LinearMap.range (diffMap K c τ) ≤
      Submodule.span K ({mk_e K c s₁ s₃, mk_e K c s₂ s₃} : Set (DeletedPermModule K c)) := by
    rintro _ ⟨q, rfl⟩
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      let w : Fin c → K := fun k => v.1 (τ⁻¹ k) - v.1 k
      have hw_sum : w s₁ + w s₂ + w s₃ = 0 := by
        have hzero : ∑ k : Fin c, w k = 0 := by
          change ∑ k : Fin c, (v.1 (τ.symm k) - v.1 k) = 0
          rw [Finset.sum_sub_distrib, Equiv.sum_comp τ.symm v.1, sub_self]
        have hout : ∀ k : Fin c, k ∉ ({s₁, s₂, s₃} : Finset (Fin c)) → w k = 0 := fun k hk => by
          rw [hmem_s] at hk
          have hτinv : τ.symm k = k := by
            rw [Equiv.symm_apply_eq]
            exact (Perm.notMem_support.1 hk).symm
          change v.1 (τ.symm k) - v.1 k = 0
          rw [hτinv, sub_self]
        rw [← Finset.sum_subset (Finset.subset_univ ({s₁, s₂, s₃} : Finset (Fin c)))
          (fun k _ hk => hout k hk)] at hzero
        rw [Finset.sum_insert (by simp [hs12, hs13]),
          Finset.sum_insert (by simp [hs23]), Finset.sum_singleton] at hzero
        linear_combination hzero
      have hw_eq : (diffMap K c τ) (Submodule.Quotient.mk v) =
          w s₁ • mk_e K c s₁ s₃ + w s₂ • mk_e K c s₂ s₃ := by
        change Submodule.Quotient.mk (sumZeroPermLinear K c τ v - v) =
          Submodule.Quotient.mk (w s₁ • vec_e K c s₁ s₃ + w s₂ • vec_e K c s₂ s₃)
        congr 1
        ext k
        change w k = w s₁ * ((if k = s₁ then 1 else 0) - (if k = s₃ then 1 else 0)) +
          w s₂ * ((if k = s₂ then 1 else 0) - (if k = s₃ then 1 else 0))
        by_cases hk1 : k = s₁
        · subst hk1; simp [hs12, hs13]
        · by_cases hk2 : k = s₂
          · subst hk2; simp [hs12.symm, hs23]
          · by_cases hk3 : k = s₃
            · subst hk3; simp [hs13.symm, hs23.symm]; linear_combination hw_sum
            · have hk_not : k ∉ τ.support := by
                rw [← hmem_s]; intro h
                simp only [Finset.mem_insert, Finset.mem_singleton] at h
                tauto
              have hτinv : τ⁻¹ k = k := by
                rw [Perm.inv_eq_iff_eq]; exact (Perm.notMem_support.1 hk_not).symm
              simp only [w, hτinv, sub_self, if_neg hk1, if_neg hk2, if_neg hk3,
                sub_zero, mul_zero, add_zero]
      rw [hw_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hrange_eq : LinearMap.range (diffMap K c τ) =
      Submodule.span K ({mk_e K c s₁ s₃, mk_e K c s₂ s₃} : Set (DeletedPermModule K c)) :=
    le_antisymm hle_span hspan_le
  have hlin : LinearIndependent K ![mk_e K c s₁ s₃, mk_e K c s₂ s₃] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    let f : sumZeroSubmodule K c := g 0 • vec_e K c s₁ s₃ + g 1 • vec_e K c s₂ s₃
    have hf_mk : (Submodule.Quotient.mk f : DeletedPermModule K c) = 0 := by
      simpa [f, Fin.sum_univ_two, mk_e] using hg
    have hd₀1 : d₀ ≠ s₁ := fun h => hd₀ (h ▸ by simp)
    have hd₀2 : d₀ ≠ s₂ := fun h => hd₀ (h ▸ by simp)
    have hd₀3 : d₀ ≠ s₃ := fun h => hd₀ (h ▸ by simp)
    have hfd₀ : f.1 d₀ = 0 := by simp [f, vec_e, hd₀1, hd₀2, hd₀3]
    have hf0 := val_eq_zero_of_mk_eq_zero hfd₀ hf_mk
    fin_cases i
    · have h0 := congrArg (fun z : sumZeroSubmodule K c => z.1 s₁) hf0
      simpa [f, vec_e, hs12, hs13] using h0
    · have h1 := congrArg (fun z : sumZeroSubmodule K c => z.1 s₂) hf0
      simpa [f, vec_e, hs12.symm, hs23] using h1
  refine ⟨?_, fun a b hab => ?_⟩
  · rw [hrange_eq]
    have hsp : Submodule.span K (Set.range ![mk_e K c s₁ s₃, mk_e K c s₂ s₃]) =
        Submodule.span K ({mk_e K c s₁ s₃, mk_e K c s₂ s₃} : Set (DeletedPermModule K c)) := by
      congr 1; ext x
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
    rw [← hsp, finrank_span_eq_card hlin, Fintype.card_fin]
  · constructor
    · intro hm
      rw [hrange_eq, Submodule.mem_span_pair] at hm
      obtain ⟨α, β, hαβ⟩ := hm
      let w : sumZeroSubmodule K c := α • vec_e K c s₁ s₃ + β • vec_e K c s₂ s₃ - vec_e K c a b
      have hw_mk : (Submodule.Quotient.mk w : DeletedPermModule K c) = 0 := by
        change α • mk_e K c s₁ s₃ + β • mk_e K c s₂ s₃ - mk_e K c a b = 0
        rw [hαβ, sub_self]
      let bad : Finset (Fin c) := {s₁, s₂, s₃, a, b}
      have hlt_bad : bad.card < (Finset.univ : Finset (Fin c)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        dsimp only [bad]
        have hcb : ({s₁, s₂, s₃, a, b} : Finset (Fin c)).card ≤ 5 := by
          have h1 := Finset.card_insert_le s₁ {s₂, s₃, a, b}
          have h2 := Finset.card_insert_le s₂ {s₃, a, b}
          have h3 := Finset.card_insert_le s₃ {a, b}
          have h4 := Finset.card_le_two (a := a) (b := b)
          omega
        omega
      obtain ⟨d₁, -, hd₁⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_bad
      have hd1_s1 : d₁ ≠ s₁ := fun h => hd₁ (h ▸ by simp [bad])
      have hd1_s2 : d₁ ≠ s₂ := fun h => hd₁ (h ▸ by simp [bad])
      have hd1_s3 : d₁ ≠ s₃ := fun h => hd₁ (h ▸ by simp [bad])
      have hd1_a : d₁ ≠ a := fun h => hd₁ (h ▸ by simp [bad])
      have hd1_b : d₁ ≠ b := fun h => hd₁ (h ▸ by simp [bad])
      have hwd₁ : w.1 d₁ = 0 := by simp [w, vec_e, hd1_s1, hd1_s2, hd1_s3, hd1_a, hd1_b]
      have hw0 := val_eq_zero_of_mk_eq_zero hwd₁ hw_mk
      have ha_mem : a ∈ τ.support := by
        by_contra ha_not
        rw [← hmem_s] at ha_not
        have ha1 : a ≠ s₁ := fun h => ha_not (h ▸ by simp)
        have ha2 : a ≠ s₂ := fun h => ha_not (h ▸ by simp)
        have ha3 : a ≠ s₃ := fun h => ha_not (h ▸ by simp)
        have hwa := congrArg (fun z : sumZeroSubmodule K c => z.1 a) hw0
        simp [w, vec_e, ha1, ha2, ha3, hab] at hwa
      have hb_mem : b ∈ τ.support := by
        by_contra hb_not
        rw [← hmem_s] at hb_not
        have hb1 : b ≠ s₁ := fun h => hb_not (h ▸ by simp)
        have hb2 : b ≠ s₂ := fun h => hb_not (h ▸ by simp)
        have hb3 : b ≠ s₃ := fun h => hb_not (h ▸ by simp)
        have hwb := congrArg (fun z : sumZeroSubmodule K c => z.1 b) hw0
        simp [w, vec_e, hb1, hb2, hb3, hab.symm] at hwb
      exact ⟨ha_mem, hb_mem⟩
    · rintro ⟨ha, hb⟩
      have h_all : ∀ z ∈ ({s₁, s₂, s₃} : Finset (Fin c)),
          mk_e K c z s₃ ∈ Submodule.span K ({mk_e K c s₁ s₃, mk_e K c s₂ s₃} :
            Set (DeletedPermModule K c)) := by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact Submodule.subset_span (Set.mem_insert _ _)
        · rcases Finset.mem_insert.1 hz with rfl | hz
          · exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
          · rw [Finset.mem_singleton.1 hz, mk_e_self]; exact Submodule.zero_mem _
      rw [hrange_eq]
      have ha' := h_all a ((hmem_s a).2 ha)
      have hb' := h_all b ((hmem_s b).2 hb)
      have hsub := Submodule.sub_mem _ ha' hb'
      rwa [sub_eq_add_neg, ← mk_e_swap, mk_e_add_mk_e] at hsub

private lemma three_le_finrank_diffMap_of_order_three {K : Type*} [Field K] {c : ℕ}
    (hc : 7 ≤ c) {σ : Perm (Fin c)} (ho : orderOf σ = 3) (hnot : ¬ σ.IsThreeCycle) :
    3 ≤ Module.finrank K (LinearMap.range (diffMap K c σ)) := by
  classical
  have hσ3 : σ ^ 3 = 1 := ho ▸ pow_orderOf_eq_one σ
  have hne1 : σ ≠ 1 := by
    intro h
    rw [h, orderOf_one] at ho
    omega
  have hsup_ne : σ.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [Perm.support_eq_empty_iff] at h
    exact hne1 h
  obtain ⟨a₁, ha₁⟩ := hsup_ne
  have hσa₁_ne : σ a₁ ≠ a₁ := Perm.mem_support.1 ha₁
  have hσ2a₁_ne1 : σ (σ a₁) ≠ a₁ := by
    intro h
    have h3 : σ (σ (σ a₁)) = a₁ := by change (σ ^ 3) a₁ = a₁; rw [hσ3, Perm.one_apply]
    rw [h] at h3
    exact hσa₁_ne h3
  have hσ2a₁_ne2 : σ (σ a₁) ≠ σ a₁ := fun h => hσa₁_ne (σ.injective h)
  let orb₁ : Finset (Fin c) := {a₁, σ a₁, σ (σ a₁)}
  have horb₁_sub : orb₁ ⊆ σ.support := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact ha₁
    · rcases Finset.mem_insert.1 hz with rfl | hz
      · exact Perm.apply_mem_support.2 ha₁
      · rw [Finset.mem_singleton.1 hz]
        exact Perm.apply_mem_support.2 (Perm.apply_mem_support.2 ha₁)
  have hnot_sub : ¬ σ.support ⊆ orb₁ := by
    intro hsub
    have hcard : σ.support.card = 3 := by
      have heq := Finset.Subset.antisymm hsub horb₁_sub
      rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hσ2a₁_ne2.symm]
      · simp [hσa₁_ne.symm, hσ2a₁_ne1.symm]
    exact hnot (card_support_eq_three_iff.1 hcard)
  obtain ⟨a₂, ha₂_sup, ha₂_not⟩ := Finset.not_subset.1 hnot_sub
  have hσa₂_ne : σ a₂ ≠ a₂ := Perm.mem_support.1 ha₂_sup
  have hσ2a₂_ne1 : σ (σ a₂) ≠ a₂ := by
    intro h
    have h3 : σ (σ (σ a₂)) = a₂ := by change (σ ^ 3) a₂ = a₂; rw [hσ3, Perm.one_apply]
    rw [h] at h3
    exact hσa₂_ne h3
  have hσ2a₂_ne2 : σ (σ a₂) ≠ σ a₂ := fun h => hσa₂_ne (σ.injective h)
  have horb₁_closed : ∀ z ∈ orb₁, σ z ∈ orb₁ ∧ σ⁻¹ z ∈ orb₁ := by
    intro z hz
    have h3 : σ (σ (σ a₁)) = a₁ := by change (σ ^ 3) a₁ = a₁; rw [hσ3, Perm.one_apply]
    rcases Finset.mem_insert.1 hz with rfl | hz
    · constructor
      · simp [orb₁]
      · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton.2 ?_))
        rw [Perm.inv_eq_iff_eq]; exact h3.symm
    · rcases Finset.mem_insert.1 hz with rfl | hz
      · constructor
        · simp [orb₁]
        · show σ.symm (σ a₁) ∈ orb₁; rw [Equiv.symm_apply_apply]; exact Finset.mem_insert_self _ _
      · rw [Finset.mem_singleton.1 hz]
        refine ⟨?_, ?_⟩
        · rw [h3]; exact Finset.mem_insert_self _ _
        · show σ.symm (σ (σ a₁)) ∈ orb₁; rw [Equiv.symm_apply_apply]; simp [orb₁]
  have hσa₂_not : σ a₂ ∉ orb₁ := fun h => ha₂_not (by
    have := (horb₁_closed (σ a₂) h).2
    simpa using this)
  have hσ2a₂_not : σ (σ a₂) ∉ orb₁ := fun h => hσa₂_not (by
    have := (horb₁_closed (σ (σ a₂)) h).2
    simpa using this)
  let all6 : Finset (Fin c) := {a₁, σ a₁, σ (σ a₁), a₂, σ a₂, σ (σ a₂)}
  have hall6_lt : all6.card < (Finset.univ : Finset (Fin c)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    dsimp only [all6]
    have c1 := Finset.card_insert_le a₁ {σ a₁, σ (σ a₁), a₂, σ a₂, σ (σ a₂)}
    have c2 := Finset.card_insert_le (σ a₁) {σ (σ a₁), a₂, σ a₂, σ (σ a₂)}
    have c3 := Finset.card_insert_le (σ (σ a₁)) {a₂, σ a₂, σ (σ a₂)}
    have c4 := Finset.card_insert_le a₂ {σ a₂, σ (σ a₂)}
    have c5 := Finset.card_le_two (a := σ a₂) (b := σ (σ a₂))
    omega
  obtain ⟨d₀, -, hd₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hall6_lt
  let v₁ : DeletedPermModule K c := diffMap K c σ (mk_e K c a₁ a₂)
  let v₂ : DeletedPermModule K c := diffMap K c σ (mk_e K c (σ a₁) a₂)
  let v₃ : DeletedPermModule K c := diffMap K c σ (mk_e K c a₁ (σ (σ a₂)))
  have h3_orb2 : σ (σ (σ a₂)) = a₂ := by change (σ ^ 3) a₂ = a₂; rw [hσ3, Perm.one_apply]
  have hv1_mem : v₁ ∈ LinearMap.range (diffMap K c σ) := ⟨_, rfl⟩
  have hv2_mem : v₂ ∈ LinearMap.range (diffMap K c σ) := ⟨_, rfl⟩
  have hv3_mem : v₃ ∈ LinearMap.range (diffMap K c σ) := ⟨_, rfl⟩
  have hv1_eq : v₁ = mk_e K c (σ a₁) (σ a₂) - mk_e K c a₁ a₂ := by
    simp [v₁, diffMap, deletedPermLinear_mk_e]
  have hv2_eq : v₂ = mk_e K c (σ (σ a₁)) (σ a₂) - mk_e K c (σ a₁) a₂ := by
    simp [v₂, diffMap, deletedPermLinear_mk_e]
  have hv3_eq : v₃ = mk_e K c (σ a₁) a₂ - mk_e K c a₁ (σ (σ a₂)) := by
    simp [v₃, diffMap, deletedPermLinear_mk_e, h3_orb2]
  have hlin : LinearIndependent K ![v₁, v₂, v₃] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let f : sumZeroSubmodule K c :=
      g 0 • (vec_e K c (σ a₁) (σ a₂) - vec_e K c a₁ a₂) +
      g 1 • (vec_e K c (σ (σ a₁)) (σ a₂) - vec_e K c (σ a₁) a₂) +
      g 2 • (vec_e K c (σ a₁) a₂ - vec_e K c a₁ (σ (σ a₂)))
    have hf_mk : (Submodule.Quotient.mk f : DeletedPermModule K c) = 0 := by
      simpa [f, Fin.sum_univ_three, hv1_eq, hv2_eq, hv3_eq, mk_e] using hg
    have hd0_ne : ∀ z ∈ all6, d₀ ≠ z := fun z hz h => hd₀ (h ▸ hz)
    have hfd₀ : f.1 d₀ = 0 := by
      simp [f, vec_e,
        hd0_ne a₁ (by simp [all6]), hd0_ne (σ a₁) (by simp [all6]),
        hd0_ne (σ (σ a₁)) (by simp [all6]), hd0_ne a₂ (by simp [all6]),
        hd0_ne (σ a₂) (by simp [all6]), hd0_ne (σ (σ a₂)) (by simp [all6])]
    have hf0 := val_eq_zero_of_mk_eq_zero hfd₀ hf_mk
    have h_diff_orb : ∀ x ∈ orb₁, ∀ y ∈ ({a₂, σ a₂, σ (σ a₂)} : Finset (Fin c)), x ≠ y := by
      intro x hx y hy hxy
      subst hxy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact ha₂_not hx
      · rcases Finset.mem_insert.1 hy with rfl | hy
        · exact hσa₂_not hx
        · rw [Finset.mem_singleton.1 hy] at hx; exact hσ2a₂_not hx
    have hg1 : g 1 = 0 := by
      have h1 : σ (σ a₁) ≠ σ a₁ := hσ2a₁_ne2
      have h2 : σ (σ a₁) ≠ a₁ := hσ2a₁_ne1
      have h3 : σ (σ a₁) ≠ a₂ := h_diff_orb _ (by simp [orb₁]) _ (by simp)
      have h4 : σ (σ a₁) ≠ σ a₂ := h_diff_orb _ (by simp [orb₁]) _ (by simp)
      have h5 : σ (σ a₁) ≠ σ (σ a₂) := h_diff_orb _ (by simp [orb₁]) _ (by simp)
      have h := congrArg (fun z : sumZeroSubmodule K c => z.1 (σ (σ a₁))) hf0
      simpa [f, vec_e, h1, h2, h3, h4, h5] using h
    have hg2 : g 2 = 0 := by
      have h1 : σ (σ a₂) ≠ a₁ := (h_diff_orb _ (by simp [orb₁]) _ (by simp)).symm
      have h2 : σ (σ a₂) ≠ σ a₁ := (h_diff_orb _ (by simp [orb₁]) _ (by simp)).symm
      have h3 : σ (σ a₂) ≠ σ (σ a₁) := (h_diff_orb _ (by simp [orb₁]) _ (by simp)).symm
      have h4 : σ (σ a₂) ≠ a₂ := hσ2a₂_ne1
      have h5 : σ (σ a₂) ≠ σ a₂ := hσ2a₂_ne2
      have h := congrArg (fun z : sumZeroSubmodule K c => z.1 (σ (σ a₂))) hf0
      simpa [f, vec_e, h1, h2, h3, h4, h5] using h
    have hg0 : g 0 = 0 := by
      have h1 : a₁ ≠ σ a₁ := hσa₁_ne.symm
      have h2 : a₁ ≠ σ (σ a₁) := hσ2a₁_ne1.symm
      have h3 : a₁ ≠ a₂ := h_diff_orb _ (by simp [orb₁]) _ (by simp)
      have h4 : a₁ ≠ σ a₂ := h_diff_orb _ (by simp [orb₁]) _ (by simp)
      have h5 : a₁ ≠ σ (σ a₂) := h_diff_orb _ (by simp [orb₁]) _ (by simp)
      have he1 : (vec_e K c (σ a₁) (σ a₂)).1 a₁ = 0 := by simp [vec_e, h1, h4]
      have he2 : (vec_e K c a₁ a₂).1 a₁ = 1 := by simp [vec_e, h3]
      have he3 : (vec_e K c (σ (σ a₁)) (σ a₂)).1 a₁ = 0 := by simp [vec_e, h2, h4]
      have he4 : (vec_e K c (σ a₁) a₂).1 a₁ = 0 := by simp [vec_e, h1, h3]
      have he5 : (vec_e K c (σ a₁) a₂).1 a₁ = 0 := by simp [vec_e, h1, h3]
      have he6 : (vec_e K c a₁ (σ (σ a₂))).1 a₁ = 1 := by simp [vec_e, h5]
      have h := congrArg (fun z : sumZeroSubmodule K c => z.1 a₁) hf0
      change g 0 * ((vec_e K c (σ a₁) (σ a₂)).1 a₁ - (vec_e K c a₁ a₂).1 a₁) +
          g 1 * ((vec_e K c (σ (σ a₁)) (σ a₂)).1 a₁ - (vec_e K c (σ a₁) a₂).1 a₁) +
          g 2 * ((vec_e K c (σ a₁) a₂).1 a₁ - (vec_e K c a₁ (σ (σ a₂))).1 a₁) = 0 at h
      rw [he1, he2, he3, he4, he6, hg1, hg2] at h
      simpa using h
    intro i; fin_cases i <;> assumption
  have hsp : Submodule.span K (Set.range ![v₁, v₂, v₃]) ≤ LinearMap.range (diffMap K c σ) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> assumption
  calc 3 = Fintype.card (Fin 3) := (Fintype.card_fin 3).symm
    _ = Module.finrank K (Submodule.span K (Set.range ![v₁, v₂, v₃])) :=
      (finrank_span_eq_card hlin).symm
    _ ≤ Module.finrank K (LinearMap.range (diffMap K c σ)) := Submodule.finrank_mono hsp

private noncomputable def edgeLine (K : Type*) [Field K] (c : ℕ)
    (S : {S : Finset (Fin c) // S.card = 2}) : Submodule K (DeletedPermModule K c) :=
  Submodule.span K { x | ∃ i ∈ S.1, ∃ j ∈ S.1, x = mk_e K c i j }

private lemma edgeLine_eq_span_singleton {K : Type*} [Field K] {c : ℕ}
    {S : {S : Finset (Fin c) // S.card = 2}} {a b : Fin c} (hab : a ≠ b)
    (hS : S.1 = {a, b}) :
    edgeLine K c S = K ∙ mk_e K c a b := by
  refine le_antisymm ?_ ?_
  · dsimp only [edgeLine]
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, j, hj, rfl⟩
    rw [hS] at hi hj
    rcases Finset.mem_insert.1 hi with hia | hi
    · rcases Finset.mem_insert.1 hj with hja | hj
      · rw [hia, hja, mk_e_self]; exact Submodule.zero_mem (K ∙ mk_e K c a b)
      · rw [hia, Finset.mem_singleton.1 hj]; exact Submodule.mem_span_singleton_self _
    · rw [Finset.mem_singleton.1 hi]
      rcases Finset.mem_insert.1 hj with hja | hj
      · rw [hja, mk_e_swap (K := K) (c := c) a b]
        exact (K ∙ mk_e K c a b).neg_mem (Submodule.mem_span_singleton_self _)
      · rw [Finset.mem_singleton.1 hj, mk_e_self]; exact Submodule.zero_mem (K ∙ mk_e K c a b)
  · dsimp only [edgeLine]
    rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨a, by rw [hS]; simp, b, by rw [hS]; simp, rfl⟩

private lemma finrank_edgeLine {K : Type*} [Field K] {c : ℕ} (hc : 3 ≤ c)
    (S : {S : Finset (Fin c) // S.card = 2}) :
    Module.finrank K (edgeLine K c S) = 1 := by
  obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.1 S.2
  rw [edgeLine_eq_span_singleton hab hS]
  exact finrank_span_singleton (mk_e_ne_zero hc hab)

private lemma edgeLine_inj {K : Type*} [Field K] {c : ℕ} (hc : 6 ≤ c)
    {S₁ S₂ : {S : Finset (Fin c) // S.card = 2}}
    (heq : edgeLine K c S₁ = edgeLine K c S₂) : S₁ = S₂ := by
  obtain ⟨a, b, hab, hS₁⟩ := Finset.card_eq_two.1 S₁.2
  obtain ⟨c', d', hcd, hS₂⟩ := Finset.card_eq_two.1 S₂.2
  have hm : mk_e K c a b ∈ edgeLine K c S₂ := by
    rw [← heq, edgeLine_eq_span_singleton hab hS₁]
    exact Submodule.mem_span_singleton_self _
  rw [edgeLine_eq_span_singleton hcd hS₂, Submodule.mem_span_singleton] at hm
  obtain ⟨α, hα⟩ := hm
  let w : sumZeroSubmodule K c := α • vec_e K c c' d' - vec_e K c a b
  have hw_mk : (Submodule.Quotient.mk w : DeletedPermModule K c) = 0 := by
    change α • mk_e K c c' d' - mk_e K c a b = 0; rw [hα, sub_self]
  let bad : Finset (Fin c) := {a, b, c', d'}
  have hlt : bad.card < (Finset.univ : Finset (Fin c)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    dsimp only [bad]
    have c1 := Finset.card_insert_le a {b, c', d'}
    have c2 := Finset.card_insert_le b {c', d'}
    have c3 := Finset.card_le_two (a := c') (b := d')
    omega
  obtain ⟨d₀, -, hd₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hwd₀ : w.1 d₀ = 0 := by
    have ha0 : d₀ ≠ a := fun h => hd₀ (h ▸ by simp [bad])
    have hb0 : d₀ ≠ b := fun h => hd₀ (h ▸ by simp [bad])
    have hc0 : d₀ ≠ c' := fun h => hd₀ (h ▸ by simp [bad])
    have hd0 : d₀ ≠ d' := fun h => hd₀ (h ▸ by simp [bad])
    simp [w, vec_e, ha0, hb0, hc0, hd0]
  have hw0 := val_eq_zero_of_mk_eq_zero hwd₀ hw_mk
  have ha_in : a ∈ ({c', d'} : Finset (Fin c)) := by
    by_contra h
    have h1 : a ≠ c' := fun e => h (e ▸ by simp)
    have h2 : a ≠ d' := fun e => h (e ▸ by simp)
    have hwa := congrArg (fun z : sumZeroSubmodule K c => z.1 a) hw0
    simp [w, vec_e, h1, h2, hab] at hwa
  have hb_in : b ∈ ({c', d'} : Finset (Fin c)) := by
    by_contra h
    have h1 : b ≠ c' := fun e => h (e ▸ by simp)
    have h2 : b ≠ d' := fun e => h (e ▸ by simp)
    have hwb := congrArg (fun z : sumZeroSubmodule K c => z.1 b) hw0
    simp [w, vec_e, h1, h2, hab.symm] at hwb
  apply Subtype.ext
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [S₁.2, S₂.2])
  intro x hx
  rw [hS₁] at hx
  rw [hS₂]
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact ha_in
  · rw [Finset.mem_singleton.1 hx]; exact hb_in

private lemma edgeLine_le_range_diffMap_iff {K : Type*} [Field K] {c : ℕ} (hc : 6 ≤ c)
    (S : {S : Finset (Fin c) // S.card = 2}) {τ : Perm (Fin c)} (hτ : τ.IsThreeCycle) :
    edgeLine K c S ≤ LinearMap.range (diffMap K c τ) ↔ S.1 ⊆ τ.support := by
  obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.1 S.2
  rw [edgeLine_eq_span_singleton hab hS, Submodule.span_singleton_le_iff_mem,
    (diffMap_threeCycle_range hc hτ).2 a b hab, hS]
  simp [Finset.insert_subset_iff]

private lemma deletedPermLinear_inj {K : Type*} [Field K] {c : ℕ} (hc : 7 ≤ c) :
    Function.Injective (deletedPermLinear K c) := by
  intro σ₁ σ₂ hσ
  apply Perm.ext; intro i
  by_contra hne
  have hbad1 : ({i, σ₁⁻¹ (σ₂ i), σ₂⁻¹ (σ₁ i)} : Finset (Fin c)).card <
      (Finset.univ : Finset (Fin c)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have c1 := Finset.card_insert_le i {σ₁⁻¹ (σ₂ i), σ₂⁻¹ (σ₁ i)}
    have c2 := Finset.card_le_two (a := σ₁⁻¹ (σ₂ i)) (b := σ₂⁻¹ (σ₁ i))
    omega
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad1
  have hki : k ≠ i := fun h => hk (h ▸ by simp)
  have hk2 : σ₂ k ≠ σ₁ i := fun h => hk (by
    have hk' : k = σ₂.symm (σ₁ i) := by rw [← h, Equiv.symm_apply_apply]
    rw [hk']; simp)
  have heq_mk : mk_e K c (σ₁ i) (σ₁ k) = mk_e K c (σ₂ i) (σ₂ k) := by
    simpa [deletedPermLinear_mk_e] using
      congrArg (fun e : DeletedPermModule K c ≃ₗ[K] DeletedPermModule K c => e (mk_e K c i k)) hσ
  have hbad2 : ({σ₁ i, σ₁ k, σ₂ i, σ₂ k} : Finset (Fin c)).card <
      (Finset.univ : Finset (Fin c)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have c1 := Finset.card_insert_le (σ₁ i) {σ₁ k, σ₂ i, σ₂ k}
    have c2 := Finset.card_insert_le (σ₁ k) {σ₂ i, σ₂ k}
    have c3 := Finset.card_le_two (a := σ₂ i) (b := σ₂ k)
    omega
  obtain ⟨d₀, -, hd₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad2
  let w : sumZeroSubmodule K c := vec_e K c (σ₁ i) (σ₁ k) - vec_e K c (σ₂ i) (σ₂ k)
  have hw_mk : (Submodule.Quotient.mk w : DeletedPermModule K c) = 0 := by
    change mk_e K c (σ₁ i) (σ₁ k) - mk_e K c (σ₂ i) (σ₂ k) = 0; rw [heq_mk, sub_self]
  have hwd₀ : w.1 d₀ = 0 := by
    have h1 : d₀ ≠ σ₁ i := fun h => hd₀ (h ▸ by simp)
    have h2 : d₀ ≠ σ₁ k := fun h => hd₀ (h ▸ by simp)
    have h3 : d₀ ≠ σ₂ i := fun h => hd₀ (h ▸ by simp)
    have h4 : d₀ ≠ σ₂ k := fun h => hd₀ (h ▸ by simp)
    simp [w, vec_e, h1, h2, h3, h4]
  have hw0 := val_eq_zero_of_mk_eq_zero hwd₀ hw_mk
  have hwi := congrArg (fun z : sumZeroSubmodule K c => z.1 (σ₁ i)) hw0
  have hne_k1 : σ₁ i ≠ σ₁ k := fun h => hki (σ₁.injective h).symm
  simp [w, vec_e, hne_k1, hne, hk2.symm] at hwi

private lemma deletedPerm_scalar_of_fix_edges {K : Type*} [Field K] {c : ℕ} (hc : 7 ≤ c)
    (L₀ : DeletedPermModule K c ≃ₗ[K] DeletedPermModule K c)
    (hL₀_edge : ∀ a b : Fin c, a ≠ b →
      ∃ c_ab : Kˣ, L₀ (mk_e K c a b) = (c_ab : K) • mk_e K c a b) :
    ∃ u : Kˣ, ∀ x : DeletedPermModule K c, L₀ x = (u : K) • x := by
  classical
  let i₀ : Fin c := ⟨0, by omega⟩
  let i₁ : Fin c := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  obtain ⟨u, hu⟩ := hL₀_edge i₀ i₁ hi01
  have htriple : ∀ a b d : Fin c, a ≠ b → b ≠ d → a ≠ d →
      ∀ (ua ub ud : K), L₀ (mk_e K c a b) = ua • mk_e K c a b →
        L₀ (mk_e K c b d) = ub • mk_e K c b d →
        L₀ (mk_e K c a d) = ud • mk_e K c a d →
        ua = ud ∧ ub = ud := by
    intro a b d hab hbd had ua ub ud ha hb hd
    have hadd : L₀ (mk_e K c a b) + L₀ (mk_e K c b d) = L₀ (mk_e K c a d) := by
      rw [← map_add, mk_e_add_mk_e]
    rw [ha, hb, hd] at hadd
    have hlt : ({a, b, d} : Finset (Fin c)).card < (Finset.univ : Finset (Fin c)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      have c1 := Finset.card_insert_le a {b, d}
      have c2 := Finset.card_le_two (a := b) (b := d)
      omega
    obtain ⟨d₀, -, hd₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    let w : sumZeroSubmodule K c := (ua - ud) • vec_e K c a b + (ub - ud) • vec_e K c b d
    have hw_mk : (Submodule.Quotient.mk w : DeletedPermModule K c) = 0 := by
      change (ua - ud) • mk_e K c a b + (ub - ud) • mk_e K c b d = 0
      rw [sub_smul, sub_smul]
      calc ua • mk_e K c a b - ud • mk_e K c a b + (ub • mk_e K c b d - ud • mk_e K c b d)
          = (ua • mk_e K c a b + ub • mk_e K c b d) - (ud • mk_e K c a b + ud • mk_e K c b d) := by abel
        _ = ud • mk_e K c a d - ud • (mk_e K c a b + mk_e K c b d) := by rw [hadd, smul_add]
        _ = 0 := by rw [mk_e_add_mk_e, sub_self]
    have hwd : w.1 d₀ = 0 := by
      have hda : d₀ ≠ a := fun h => hd₀ (h ▸ by simp)
      have hdb : d₀ ≠ b := fun h => hd₀ (h ▸ by simp)
      have hdd : d₀ ≠ d := fun h => hd₀ (h ▸ by simp)
      simp [w, vec_e, hda, hdb, hdd]
    have hw0 := val_eq_zero_of_mk_eq_zero hwd hw_mk
    have hwa := congrArg (fun z : sumZeroSubmodule K c => z.1 a) hw0
    have hwd' := congrArg (fun z : sumZeroSubmodule K c => z.1 d) hw0
    simp [w, vec_e, hab, had, hbd.symm, had.symm] at hwa hwd'
    exact ⟨sub_eq_zero.1 hwa, (sub_eq_zero.1 hwd').symm⟩
  have hfrom_i0 : ∀ x : Fin c, x ≠ i₀ → L₀ (mk_e K c i₀ x) = (u : K) • mk_e K c i₀ x := by
    intro x hx
    by_cases hx1 : x = i₁
    · subst hx1; exact hu
    · obtain ⟨ux, hux⟩ := hL₀_edge i₀ x hx.symm
      obtain ⟨u1x, hu1x⟩ := hL₀_edge i₁ x (Ne.symm hx1)
      have hres := htriple i₀ i₁ x hi01 (Ne.symm hx1) hx.symm u u1x ux hu hu1x hux
      rw [hux, hres.1]
  have hL₀_all : ∀ a b : Fin c, L₀ (mk_e K c a b) = (u : K) • mk_e K c a b := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp [mk_e_self]
    · by_cases ha0 : a = i₀
      · subst ha0; exact hfrom_i0 b (Ne.symm hab)
      · by_cases hb0 : b = i₀
        · subst hb0; rw [mk_e_swap, map_neg, hfrom_i0 a ha0, smul_neg]
        · obtain ⟨uab, huab⟩ := hL₀_edge a b hab
          have h1 : L₀ (mk_e K c a i₀) = (u : K) • mk_e K c a i₀ := by
            rw [mk_e_swap, map_neg, hfrom_i0 a ha0, smul_neg]
          have h2 := hfrom_i0 b hb0
          have hres := htriple a i₀ b ha0 (Ne.symm hb0) hab u u uab h1 h2 huab
          rw [huab, hres.1]
  refine ⟨u, fun x => ?_⟩
  have hmem_ker : ∀ y ∈ Submodule.span K { z : DeletedPermModule K c | ∃ i j : Fin c, z = mk_e K c i j },
      L₀ y = (u : K) • y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem _ h => rcases h with ⟨i, j, rfl⟩; exact hL₀_all i j
    | zero => simp
    | add x₁ x₂ _ _ hx₁ hx₂ => rw [map_add, smul_add, hx₁, hx₂]
    | smul a y₁ _ hy₁ => rw [map_smul, smul_comm, hy₁]
  exact hmem_ker x (by rw [span_mk_e_eq_top (by omega)]; trivial)

/-- Every `L ∈ GL(DeletedPermModule K c)` (`7 ≤ c`) normalizing `deletedPermLinear '' A_c`
is of the form `u • deletedPermLinear K c σ` for some `u : Kˣ` and `σ : Perm (Fin c)`. -/
theorem deletedPerm_normalizer_hom {K : Type*} [Field K] {c : ℕ} (hc : 7 ≤ c)
    (L : DeletedPermModule K c ≃ₗ[K] DeletedPermModule K c)
    (hnorm : ∀ τ : alternatingGroup (Fin c), ∃ τ' : alternatingGroup (Fin c),
      L.toLinearMap.comp ((deletedPermLinear K c (τ : Perm (Fin c))).toLinearMap.comp L.symm.toLinearMap) =
        (deletedPermLinear K c (τ' : Perm (Fin c))).toLinearMap) :
    ∃ (u : Kˣ) (σ : Perm (Fin c)),
      ∀ x, L x = (u : K) • deletedPermLinear K c σ x := by
  classical
  have hinj_del : Function.Injective (deletedPermLinear K c) := deletedPermLinear_inj hc
  have hconj3 : ∀ (τ : Perm (Fin c)), τ.IsThreeCycle →
      ∃ τ' : Perm (Fin c), τ'.IsThreeCycle ∧
        L.toLinearMap.comp ((deletedPermLinear K c τ).toLinearMap.comp L.symm.toLinearMap) =
          (deletedPermLinear K c τ').toLinearMap := by
    intro τ hτ
    have hsign : Perm.sign τ = 1 := hτ.sign
    obtain ⟨⟨τ', hτ'sign⟩, hτ'eq⟩ := hnorm ⟨τ, hsign⟩
    refine ⟨τ', ?_, hτ'eq⟩
    have hdiff_conj : diffMap K c τ' = L.toLinearMap.comp ((diffMap K c τ).comp L.symm.toLinearMap) := by
      apply LinearMap.ext; intro x
      have h1 := congrArg (fun f : DeletedPermModule K c →ₗ[K] DeletedPermModule K c => f x) hτ'eq
      simp only [diffMap, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
        LinearEquiv.coe_coe] at h1 ⊢
      rw [← h1]
      simp
    have hrange_eq : LinearMap.range (diffMap K c τ') =
        Submodule.map L.toLinearMap (LinearMap.range (diffMap K c τ)) := by
      rw [hdiff_conj]
      ext y
      simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.mem_map, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨x, hx⟩; exact ⟨_, ⟨L.symm x, rfl⟩, hx⟩
      · rintro ⟨_, ⟨x, rfl⟩, hzy⟩; exact ⟨L x, by simp [← hzy]⟩
    have hfin : Module.finrank K (LinearMap.range (diffMap K c τ')) = 2 := by
      rw [hrange_eq, LinearEquiv.finrank_map_eq, (diffMap_threeCycle_range (by omega) hτ).1]
    have hτ'3 : τ' ^ 3 = 1 := by
      apply hinj_del
      rw [map_pow, map_one]
      apply LinearEquiv.ext; intro x
      have hp : ∀ n : ℕ, ((deletedPermLinear K c τ') ^ n) x =
          L (((deletedPermLinear K c τ) ^ n) (L.symm x)) := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, ih]
          have hc := congrArg (fun f : DeletedPermModule K c →ₗ[K] DeletedPermModule K c =>
            f (L (((deletedPermLinear K c τ) ^ n) (L.symm x)))) hτ'eq
          simpa using hc.symm
      have hfx := hp 3
      have hτ3_pow : τ ^ 3 = 1 := hτ.orderOf ▸ pow_orderOf_eq_one τ
      rw [← map_pow (deletedPermLinear K c) τ, hτ3_pow, map_one] at hfx
      simpa using hfx
    have hτ'ne1 : τ' ≠ 1 := by
      intro h1
      have hτ'1 : (⟨τ', hτ'sign⟩ : alternatingGroup (Fin c)) = 1 := Subtype.ext h1
      rw [hτ'1, OneMemClass.coe_one, map_one] at hτ'eq
      have heq_id : deletedPermLinear K c τ = 1 := by
        apply LinearEquiv.ext; intro x
        have hL := congrArg (fun f : DeletedPermModule K c →ₗ[K] DeletedPermModule K c =>
          L.symm.toLinearMap.comp (f.comp L.toLinearMap)) hτ'eq
        have hx := congrArg (fun f : DeletedPermModule K c →ₗ[K] DeletedPermModule K c => f x) hL
        simpa using hx
      exact hτ.ne_one (hinj_del (by rwa [map_one]))
    have hord : orderOf τ' = 3 := by
      have hdvd : orderOf τ' ∣ 3 := orderOf_dvd_of_pow_eq_one hτ'3
      rcases (Nat.dvd_prime Nat.prime_three).1 hdvd with h1 | h3
      · exfalso; exact hτ'ne1 (orderOf_eq_one_iff.1 h1)
      · exact h3
    by_contra hnot3
    have := three_le_finrank_diffMap_of_order_three (K := K) hc hord hnot3
    omega
  have himage_edge : ∀ S : {S : Finset (Fin c) // S.card = 2},
      ∃ S' : {S : Finset (Fin c) // S.card = 2},
        Submodule.map L.toLinearMap (edgeLine K c S) = edgeLine K c S' := by
    intro S
    obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.1 S.2
    have hlt1 : ({a, b} : Finset (Fin c)).card < (Finset.univ : Finset (Fin c)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; have := Finset.card_le_two (a := a) (b := b); omega
    obtain ⟨x₁, -, hx1⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt1
    have hlt2 : ({a, b, x₁} : Finset (Fin c)).card < (Finset.univ : Finset (Fin c)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      have c1 := Finset.card_insert_le a {b, x₁}
      have c2 := Finset.card_le_two (a := b) (b := x₁)
      omega
    obtain ⟨x₂, -, hx2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
    have hax1 : a ≠ x₁ := fun h => hx1 (h ▸ by simp)
    have hbx1 : b ≠ x₁ := fun h => hx1 (h ▸ by simp)
    have hax2 : a ≠ x₂ := fun h => hx2 (h ▸ by simp)
    have hbx2 : b ≠ x₂ := fun h => hx2 (h ▸ by simp)
    have hx12 : x₁ ≠ x₂ := fun h => hx2 (h ▸ by simp)
    let τ₁ : Perm (Fin c) := Equiv.swap a b * Equiv.swap a x₁
    let τ₂ : Perm (Fin c) := Equiv.swap a b * Equiv.swap a x₂
    have hτ₁ : τ₁.IsThreeCycle := Equiv.Perm.isThreeCycle_swap_mul_swap_same hab hax1 hbx1
    have hτ₂ : τ₂.IsThreeCycle := Equiv.Perm.isThreeCycle_swap_mul_swap_same hab hax2 hbx2
    have hsup₁ : τ₁.support = {a, b, x₁} := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        by_contra hzn
        have hza : z ≠ a := fun e => hzn (e ▸ by simp)
        have hzb : z ≠ b := fun e => hzn (e ▸ by simp)
        have hzx1 : z ≠ x₁ := fun e => hzn (e ▸ by simp)
        have hfix : τ₁ z = z := by
          simp [τ₁, Equiv.swap_apply_of_ne_of_ne hza hzx1, Equiv.swap_apply_of_ne_of_ne hza hzb]
        exact Perm.mem_support.1 hz hfix
      · rw [hτ₁.card_support, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton]
        · simp [hbx1]
        · simp [hab, hax1]
    have hsup₂ : τ₂.support = {a, b, x₂} := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        by_contra hzn
        have hza : z ≠ a := fun e => hzn (e ▸ by simp)
        have hzb : z ≠ b := fun e => hzn (e ▸ by simp)
        have hzx2 : z ≠ x₂ := fun e => hzn (e ▸ by simp)
        have hfix : τ₂ z = z := by
          simp [τ₂, Equiv.swap_apply_of_ne_of_ne hza hzx2, Equiv.swap_apply_of_ne_of_ne hza hzb]
        exact Perm.mem_support.1 hz hfix
      · rw [hτ₂.card_support, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton]
        · simp [hbx2]
        · simp [hab, hax2]
    obtain ⟨τ₁', hτ₁'3, hL₁⟩ := hconj3 τ₁ hτ₁
    obtain ⟨τ₂', hτ₂'3, hL₂⟩ := hconj3 τ₂ hτ₂
    have hmap_r : ∀ τ τ' : Perm (Fin c),
        L.toLinearMap.comp ((deletedPermLinear K c τ).toLinearMap.comp L.symm.toLinearMap) =
          (deletedPermLinear K c τ').toLinearMap →
        Submodule.map L.toLinearMap (LinearMap.range (diffMap K c τ)) =
          LinearMap.range (diffMap K c τ') := by
      intro τ τ' hL
      have hdiff : diffMap K c τ' = L.toLinearMap.comp ((diffMap K c τ).comp L.symm.toLinearMap) := by
        apply LinearMap.ext; intro x
        have h1 := congrArg (fun f : DeletedPermModule K c →ₗ[K] DeletedPermModule K c => f x) hL
        simp only [diffMap, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
          LinearEquiv.coe_coe] at h1 ⊢
        rw [← h1]; simp
      rw [hdiff, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    have hr1 : Submodule.map L.toLinearMap (LinearMap.range (diffMap K c τ₁)) =
        LinearMap.range (diffMap K c τ₁') := hmap_r τ₁ τ₁' hL₁
    have hr2 : Submodule.map L.toLinearMap (LinearMap.range (diffMap K c τ₂)) =
        LinearMap.range (diffMap K c τ₂') := hmap_r τ₂ τ₂' hL₂
    have hS_sub1 : edgeLine K c S ≤ LinearMap.range (diffMap K c τ₁) :=
      (edgeLine_le_range_diffMap_iff (by omega) S hτ₁).2 (by rw [hS, hsup₁]; intro z hz; simp at hz ⊢; tauto)
    have hS_sub2 : edgeLine K c S ≤ LinearMap.range (diffMap K c τ₂) :=
      (edgeLine_le_range_diffMap_iff (by omega) S hτ₂).2 (by rw [hS, hsup₂]; intro z hz; simp at hz ⊢; tauto)
    have hL_le : Submodule.map L.toLinearMap (edgeLine K c S) ≤
        LinearMap.range (diffMap K c τ₁') ⊓ LinearMap.range (diffMap K c τ₂') := by
      rw [← hr1, ← hr2]
      exact le_inf (Submodule.map_mono hS_sub1) (Submodule.map_mono hS_sub2)
    have hfin_pos : 1 ≤ Module.finrank K
        ↥(LinearMap.range (diffMap K c τ₁') ⊓ LinearMap.range (diffMap K c τ₂')) := by
      calc 1 = Module.finrank K (edgeLine K c S) := (finrank_edgeLine (by omega) S).symm
        _ = Module.finrank K (Submodule.map L.toLinearMap (edgeLine K c S)) :=
          (LinearEquiv.finrank_map_eq L _).symm
        _ ≤ Module.finrank K
            ↥(LinearMap.range (diffMap K c τ₁') ⊓ LinearMap.range (diffMap K c τ₂')) :=
          Submodule.finrank_mono hL_le
    let T₁ := τ₁'.support
    let T₂ := τ₂'.support
    have hrange_ne : LinearMap.range (diffMap K c τ₁') ≠ LinearMap.range (diffMap K c τ₂') := by
      intro hrange_eq'
      rw [← hr1, ← hr2] at hrange_eq'
      have hrange12 : LinearMap.range (diffMap K c τ₁) = LinearMap.range (diffMap K c τ₂) := by
        ext z
        have hz : L z ∈ Submodule.map L.toLinearMap (LinearMap.range (diffMap K c τ₁)) ↔
            L z ∈ Submodule.map L.toLinearMap (LinearMap.range (diffMap K c τ₂)) := by
          rw [hrange_eq']
        simpa using hz
      have hx1_in : mk_e K c a x₁ ∈ LinearMap.range (diffMap K c τ₁) := by
        rw [(diffMap_threeCycle_range (by omega) hτ₁).2 a x₁ hax1, hsup₁]; simp
      rw [hrange12, (diffMap_threeCycle_range (by omega) hτ₂).2 a x₁ hax1, hsup₂] at hx1_in
      simp [hax1.symm, hbx1.symm, hx12] at hx1_in
    have hinter_le_two : (T₁ ∩ T₂).card ≤ 2 := by
      by_contra hgt
      have h3 : 3 ≤ (T₁ ∩ T₂).card := by omega
      have hT1 : T₁.card = 3 := hτ₁'3.card_support
      have hT2 : T₂.card = 3 := hτ₂'3.card_support
      have hTeq : T₁ = T₂ := by
        have hs1 : T₁ ∩ T₂ = T₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have hs2 : T₁ ∩ T₂ = T₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact hs1.symm.trans hs2
      obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, hT1eq⟩ := Finset.card_eq_three.1 hT1
      have hm1 : edgeLine K c ⟨{u₁, u₃}, Finset.card_pair hu13⟩ ≤ LinearMap.range (diffMap K c τ₁') :=
        (edgeLine_le_range_diffMap_iff (by omega) _ hτ₁'3).2 (by dsimp only [T₁] at hT1eq; rw [hT1eq]; simp)
      have hm2 : edgeLine K c ⟨{u₂, u₃}, Finset.card_pair hu23⟩ ≤ LinearMap.range (diffMap K c τ₁') :=
        (edgeLine_le_range_diffMap_iff (by omega) _ hτ₁'3).2 (by dsimp only [T₁] at hT1eq; rw [hT1eq]; simp)
      have hn1 : edgeLine K c ⟨{u₁, u₃}, Finset.card_pair hu13⟩ ≤ LinearMap.range (diffMap K c τ₂') :=
        (edgeLine_le_range_diffMap_iff (by omega) _ hτ₂'3).2 (by
          dsimp only [T₁, T₂] at hTeq hT1eq; rw [← hTeq, hT1eq]; simp)
      have hn2 : edgeLine K c ⟨{u₂, u₃}, Finset.card_pair hu23⟩ ≤ LinearMap.range (diffMap K c τ₂') :=
        (edgeLine_le_range_diffMap_iff (by omega) _ hτ₂'3).2 (by
          dsimp only [T₁, T₂] at hTeq hT1eq; rw [← hTeq, hT1eq]; simp)
      have h1lt2 : edgeLine K c ⟨{u₁, u₃}, Finset.card_pair hu13⟩ ≠
          edgeLine K c ⟨{u₂, u₃}, Finset.card_pair hu23⟩ := by
        intro h
        have heq := Subtype.ext_iff.1 (edgeLine_inj (by omega) h)
        dsimp only at heq
        have hu1_mem : u₁ ∈ ({u₂, u₃} : Finset (Fin c)) := by
          rw [← heq]; simp
        simp [hu12, hu13] at hu1_mem
      have hfin_sup : Module.finrank K ↥(edgeLine K c ⟨{u₁, u₃}, Finset.card_pair hu13⟩ ⊔
          edgeLine K c ⟨{u₂, u₃}, Finset.card_pair hu23⟩) = 2 := by
        have hlt_sub : edgeLine K c ⟨{u₁, u₃}, Finset.card_pair hu13⟩ <
            edgeLine K c ⟨{u₁, u₃}, Finset.card_pair hu13⟩ ⊔
            edgeLine K c ⟨{u₂, u₃}, Finset.card_pair hu23⟩ := by
          rw [lt_iff_le_and_ne]
          refine ⟨le_sup_left, fun h => h1lt2 ?_⟩
          have hle_right : edgeLine K c ⟨{u₂, u₃}, Finset.card_pair hu23⟩ ≤
              edgeLine K c ⟨{u₁, u₃}, Finset.card_pair hu13⟩ := by rw [h]; exact le_sup_right
          exact (Submodule.eq_of_le_of_finrank_eq hle_right
            (by rw [finrank_edgeLine (by omega), finrank_edgeLine (by omega)])).symm
        have := Submodule.finrank_lt_finrank_of_lt hlt_sub
        rw [finrank_edgeLine (by omega)] at this
        have hle2 := Submodule.finrank_mono (sup_le hm1 hm2)
        rw [(diffMap_threeCycle_range (by omega) hτ₁'3).1] at hle2
        omega
      have heq1 := Submodule.eq_of_le_of_finrank_eq (sup_le hm1 hm2)
        (by rw [hfin_sup, (diffMap_threeCycle_range (by omega) hτ₁'3).1])
      have heq2 := Submodule.eq_of_le_of_finrank_eq (sup_le hn1 hn2)
        (by rw [hfin_sup, (diffMap_threeCycle_range (by omega) hτ₂'3).1])
      exact hrange_ne (heq1.symm.trans heq2)
    have hinter_ge_two : 2 ≤ (T₁ ∩ T₂).card := by
      by_contra hlt2
      have hle1 : (T₁ ∩ T₂).card ≤ 1 := by omega
      have hinter_bot : LinearMap.range (diffMap K c τ₁') ⊓ LinearMap.range (diffMap K c τ₂') = ⊥ := by
        rw [eq_bot_iff]
        intro v hv
        rcases hv with ⟨hv1, hv2⟩
        have hexpr : ∀ (τ : Perm (Fin c)) (hτ : τ.IsThreeCycle),
            v ∈ LinearMap.range (diffMap K c τ) →
            ∃ w : sumZeroSubmodule K c, (∀ k ∉ τ.support, w.1 k = 0) ∧
              Submodule.Quotient.mk w = v := by
          intro τ hτ hvτ
          obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, hTeq⟩ := Finset.card_eq_three.1 hτ.card_support
          have h1 : edgeLine K c ⟨{u₁, u₃}, Finset.card_pair hu13⟩ ≤ LinearMap.range (diffMap K c τ) :=
            (edgeLine_le_range_diffMap_iff (by omega) _ hτ).2 (by rw [hTeq]; simp)
          have h2 : edgeLine K c ⟨{u₂, u₃}, Finset.card_pair hu23⟩ ≤ LinearMap.range (diffMap K c τ) :=
            (edgeLine_le_range_diffMap_iff (by omega) _ hτ).2 (by rw [hTeq]; simp)
          have h12_ne : edgeLine K c ⟨{u₁, u₃}, Finset.card_pair hu13⟩ ≠
              edgeLine K c ⟨{u₂, u₃}, Finset.card_pair hu23⟩ := by
            intro h
            have heq := Subtype.ext_iff.1 (edgeLine_inj (by omega) h)
            dsimp only at heq
            have hu1_mem : u₁ ∈ ({u₂, u₃} : Finset (Fin c)) := by
              rw [← heq]; simp
            simp [hu12, hu13] at hu1_mem
          have hsup_eq : edgeLine K c ⟨{u₁, u₃}, Finset.card_pair hu13⟩ ⊔
              edgeLine K c ⟨{u₂, u₃}, Finset.card_pair hu23⟩ = LinearMap.range (diffMap K c τ) := by
            refine Submodule.eq_of_le_of_finrank_eq (sup_le h1 h2) ?_
            rw [(diffMap_threeCycle_range (by omega) hτ).1]
            have hlt : edgeLine K c ⟨{u₁, u₃}, Finset.card_pair hu13⟩ <
                edgeLine K c ⟨{u₁, u₃}, Finset.card_pair hu13⟩ ⊔
                edgeLine K c ⟨{u₂, u₃}, Finset.card_pair hu23⟩ := by
              rw [lt_iff_le_and_ne]
              refine ⟨le_sup_left, fun h => h12_ne ?_⟩
              have hr : edgeLine K c ⟨{u₂, u₃}, Finset.card_pair hu23⟩ ≤
                  edgeLine K c ⟨{u₁, u₃}, Finset.card_pair hu13⟩ := by rw [h]; exact le_sup_right
              exact (Submodule.eq_of_le_of_finrank_eq hr
                (by rw [finrank_edgeLine (by omega), finrank_edgeLine (by omega)])).symm
            have := Submodule.finrank_lt_finrank_of_lt hlt
            rw [finrank_edgeLine (by omega)] at this
            have hle2 := Submodule.finrank_mono (sup_le h1 h2)
            rw [(diffMap_threeCycle_range (by omega) hτ).1] at hle2
            omega
          rw [← hsup_eq, Submodule.mem_sup] at hvτ
          obtain ⟨x, hx, y, hy, rfl⟩ := hvτ
          rw [edgeLine_eq_span_singleton hu13 rfl, Submodule.mem_span_singleton] at hx
          rw [edgeLine_eq_span_singleton hu23 rfl, Submodule.mem_span_singleton] at hy
          obtain ⟨α, rfl⟩ := hx; obtain ⟨β, rfl⟩ := hy
          refine ⟨α • vec_e K c u₁ u₃ + β • vec_e K c u₂ u₃, fun k hk => ?_, rfl⟩
          rw [hTeq] at hk
          have hk1 : k ≠ u₁ := fun h => hk (h ▸ by simp)
          have hk2 : k ≠ u₂ := fun h => hk (h ▸ by simp)
          have hk3 : k ≠ u₃ := fun h => hk (h ▸ by simp)
          simp [vec_e, hk1, hk2, hk3]
        obtain ⟨w₁, hw1_sup, hw1_eq⟩ := hexpr τ₁' hτ₁'3 hv1
        obtain ⟨w₂, hw2_sup, hw2_eq⟩ := hexpr τ₂' hτ₂'3 hv2
        have hlt_u : (T₁ ∪ T₂).card < (Finset.univ : Finset (Fin c)).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          have := Finset.card_union_le T₁ T₂
          rw [hτ₁'3.card_support, hτ₂'3.card_support] at this
          omega
        obtain ⟨d₀, -, hd₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_u
        have hw12_mk : (Submodule.Quotient.mk (w₁ - w₂) : DeletedPermModule K c) = 0 := by
          change (Submodule.Quotient.mk w₁ : DeletedPermModule K c) - Submodule.Quotient.mk w₂ = 0
          rw [hw1_eq, hw2_eq, sub_self]
        have hd0_zero : (w₁ - w₂).1 d₀ = 0 := by
          have h1 : w₁.1 d₀ = 0 := hw1_sup d₀ (fun h => hd₀ (Finset.mem_union_left _ h))
          have h2 : w₂.1 d₀ = 0 := hw2_sup d₀ (fun h => hd₀ (Finset.mem_union_right _ h))
          simp [h1, h2]
        have hw12_0 := val_eq_zero_of_mk_eq_zero hd0_zero hw12_mk
        have hw1_eq_w2 : w₁ = w₂ := sub_eq_zero.1 hw12_0
        have hw1_sub : ∀ k, k ∉ T₁ ∩ T₂ → w₁.1 k = 0 := fun k hk => by
          rw [Finset.mem_inter, not_and_or] at hk
          rcases hk with h1 | h2
          · exact hw1_sup k h1
          · rw [hw1_eq_w2]; exact hw2_sup k h2
        have hw1_zero : w₁ = 0 := by
          ext k
          by_cases hk : k ∈ T₁ ∩ T₂
          · have hsum : ∑ i : Fin c, w₁.1 i = 0 := w₁.2
            rw [← Finset.sum_subset (Finset.subset_univ (T₁ ∩ T₂)) (fun i _ hi => hw1_sub i hi)] at hsum
            have hsing : T₁ ∩ T₂ = {k} :=
              (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.2 hk)
                (by rw [Finset.card_singleton]; exact hle1)).symm
            rw [hsing, Finset.sum_singleton] at hsum
            exact hsum
          · exact hw1_sub k hk
        rw [← hw1_eq, hw1_zero]; exact Submodule.Quotient.mk_zero _
      rw [hinter_bot, finrank_bot] at hfin_pos
      omega
    have hinter_card : (T₁ ∩ T₂).card = 2 := by omega
    let S' : {S : Finset (Fin c) // S.card = 2} := ⟨T₁ ∩ T₂, hinter_card⟩
    have hS'_le1 : edgeLine K c S' ≤ LinearMap.range (diffMap K c τ₁') :=
      (edgeLine_le_range_diffMap_iff (by omega) S' hτ₁'3).2 Finset.inter_subset_left
    have hS'_le2 : edgeLine K c S' ≤ LinearMap.range (diffMap K c τ₂') :=
      (edgeLine_le_range_diffMap_iff (by omega) S' hτ₂'3).2 Finset.inter_subset_right
    have hS'_le_inf : edgeLine K c S' ≤
        LinearMap.range (diffMap K c τ₁') ⊓ LinearMap.range (diffMap K c τ₂') :=
      le_inf hS'_le1 hS'_le2
    have hinf_fin : Module.finrank K
        ↥(LinearMap.range (diffMap K c τ₁') ⊓ LinearMap.range (diffMap K c τ₂')) = 1 := by
      have hle : Module.finrank K
          ↥(LinearMap.range (diffMap K c τ₁') ⊓ LinearMap.range (diffMap K c τ₂')) ≤ 2 := by
        calc Module.finrank K ↥(LinearMap.range (diffMap K c τ₁') ⊓ LinearMap.range (diffMap K c τ₂'))
            ≤ Module.finrank K (LinearMap.range (diffMap K c τ₁')) := Submodule.finrank_mono inf_le_left
          _ = 2 := (diffMap_threeCycle_range (by omega) hτ₁'3).1
      have hne2 : Module.finrank K
          ↥(LinearMap.range (diffMap K c τ₁') ⊓ LinearMap.range (diffMap K c τ₂')) ≠ 2 := by
        intro h2
        have heq1 : LinearMap.range (diffMap K c τ₁') ⊓ LinearMap.range (diffMap K c τ₂') =
            LinearMap.range (diffMap K c τ₁') :=
          Submodule.eq_of_le_of_finrank_eq inf_le_left
            (by rw [h2, (diffMap_threeCycle_range (by omega) hτ₁'3).1])
        have heq2 : LinearMap.range (diffMap K c τ₁') ⊓ LinearMap.range (diffMap K c τ₂') =
            LinearMap.range (diffMap K c τ₂') :=
          Submodule.eq_of_le_of_finrank_eq inf_le_right
            (by rw [h2, (diffMap_threeCycle_range (by omega) hτ₂'3).1])
        exact hrange_ne (heq1.symm.trans heq2)
      omega
    have heqL : Submodule.map L.toLinearMap (edgeLine K c S) =
        LinearMap.range (diffMap K c τ₁') ⊓ LinearMap.range (diffMap K c τ₂') :=
      Submodule.eq_of_le_of_finrank_eq hL_le
        (by rw [LinearEquiv.finrank_map_eq, finrank_edgeLine (by omega) S, hinf_fin])
    have heqS' : edgeLine K c S' =
        LinearMap.range (diffMap K c τ₁') ⊓ LinearMap.range (diffMap K c τ₂') :=
      Submodule.eq_of_le_of_finrank_eq hS'_le_inf
        (by rw [finrank_edgeLine (by omega) S', hinf_fin])
    exact ⟨S', heqL.trans heqS'.symm⟩
  let φ_fun : {S : Finset (Fin c) // S.card = 2} → {S : Finset (Fin c) // S.card = 2} :=
    fun S => Classical.choose (himage_edge S)
  have hφ_spec : ∀ S, Submodule.map L.toLinearMap (edgeLine K c S) = edgeLine K c (φ_fun S) :=
    fun S => Classical.choose_spec (himage_edge S)
  have hφ_inj : Function.Injective φ_fun := by
    intro S₁ S₂ h
    have hmap : Submodule.map L.toLinearMap (edgeLine K c S₁) =
        Submodule.map L.toLinearMap (edgeLine K c S₂) := by
      rw [hφ_spec S₁, hφ_spec S₂, h]
    have heq_line : edgeLine K c S₁ = edgeLine K c S₂ := by
      ext x
      have hx : L x ∈ Submodule.map L.toLinearMap (edgeLine K c S₁) ↔
          L x ∈ Submodule.map L.toLinearMap (edgeLine K c S₂) := by
        rw [hmap]
      simpa using hx
    exact edgeLine_inj (by omega) heq_line
  have hφ_bij : Function.Bijective φ_fun := Finite.injective_iff_bijective.1 hφ_inj
  have hadj_iff : ∀ S₁ S₂ : {S : Finset (Fin c) // S.card = 2},
      (johnsonGraph (Fin c) 2).Adj S₁ S₂ ↔
        S₁ ≠ S₂ ∧ ∃ τ : Perm (Fin c), τ.IsThreeCycle ∧
          edgeLine K c S₁ ≤ LinearMap.range (diffMap K c τ) ∧
          edgeLine K c S₂ ≤ LinearMap.range (diffMap K c τ) := by
    intro S₁ S₂
    constructor
    · intro hadj
      change (S₁.1 ∩ S₂.1).card + 1 = 2 at hadj
      have hne : S₁ ≠ S₂ := fun h => by subst h; rw [Finset.inter_self, S₁.2] at hadj; omega
      have hcard_u : (S₁.1 ∪ S₂.1).card = 3 := by
        have := Finset.card_union_add_card_inter S₁.1 S₂.1
        rw [S₁.2, S₂.2] at this
        omega
      obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, hUeq⟩ := Finset.card_eq_three.1 hcard_u
      let τ := Equiv.swap u₁ u₂ * Equiv.swap u₁ u₃
      have hτ3 : τ.IsThreeCycle := Equiv.Perm.isThreeCycle_swap_mul_swap_same hu12 hu13 hu23
      have hsupτ : τ.support = S₁.1 ∪ S₂.1 := by
        refine Finset.eq_of_subset_of_card_le ?_ (by rw [hτ3.card_support, hcard_u])
        intro z hz
        rw [hUeq]
        by_contra hzn
        have h1 : z ≠ u₁ := fun e => hzn (e ▸ by simp)
        have h2 : z ≠ u₂ := fun e => hzn (e ▸ by simp)
        have h3 : z ≠ u₃ := fun e => hzn (e ▸ by simp)
        have hfix : τ z = z := by
          simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h3, Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact Perm.mem_support.1 hz hfix
      refine ⟨hne, τ, hτ3, ?_, ?_⟩
      · rw [edgeLine_le_range_diffMap_iff (by omega) S₁ hτ3, hsupτ]
        exact Finset.subset_union_left
      · rw [edgeLine_le_range_diffMap_iff (by omega) S₂ hτ3, hsupτ]
        exact Finset.subset_union_right
    · rintro ⟨hne, τ, hτ3, h1, h2⟩
      rw [edgeLine_le_range_diffMap_iff (by omega) S₁ hτ3] at h1
      rw [edgeLine_le_range_diffMap_iff (by omega) S₂ hτ3] at h2
      have hle_u : (S₁.1 ∪ S₂.1).card ≤ 3 :=
        (Finset.card_le_card (Finset.union_subset h1 h2)).trans hτ3.card_support.le
      have hne_u : S₁.1 ≠ S₂.1 := fun h => hne (Subtype.ext h)
      have hlt_inter : (S₁.1 ∩ S₂.1).card < 2 := by
        by_contra hge
        have heq1 : S₁.1 ∩ S₂.1 = S₁.1 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have heq2 : S₁.1 ∩ S₂.1 = S₂.1 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact hne_u (heq1.symm.trans heq2)
      have hge_inter : 1 ≤ (S₁.1 ∩ S₂.1).card := by
        have := Finset.card_union_add_card_inter S₁.1 S₂.1
        rw [S₁.2, S₂.2] at this
        omega
      change (S₁.1 ∩ S₂.1).card + 1 = 2
      omega
  let φ_equiv : {S : Finset (Fin c) // S.card = 2} ≃ {S : Finset (Fin c) // S.card = 2} :=
    Equiv.ofBijective φ_fun hφ_bij
  have hφ_iso_fwd : ∀ {S₁ S₂}, (johnsonGraph (Fin c) 2).Adj S₁ S₂ →
      (johnsonGraph (Fin c) 2).Adj (φ_equiv S₁) (φ_equiv S₂) := by
    intro S₁ S₂ hadj
    obtain ⟨hne, τ, hτ3, h1, h2⟩ := (hadj_iff S₁ S₂).1 hadj
    obtain ⟨τ', hτ'3, hL⟩ := hconj3 τ hτ3
    have hr : Submodule.map L.toLinearMap (LinearMap.range (diffMap K c τ)) =
        LinearMap.range (diffMap K c τ') := by
      have hdiff : diffMap K c τ' = L.toLinearMap.comp ((diffMap K c τ).comp L.symm.toLinearMap) := by
        apply LinearMap.ext; intro x
        have hx := congrArg (fun f : DeletedPermModule K c →ₗ[K] DeletedPermModule K c => f x) hL
        simp only [diffMap, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
          LinearEquiv.coe_coe] at hx ⊢
        rw [← hx]; simp
      rw [hdiff, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    refine (hadj_iff (φ_equiv S₁) (φ_equiv S₂)).2 ⟨fun h => hne (hφ_inj h), τ', hτ'3, ?_, ?_⟩
    · change edgeLine K c (φ_fun S₁) ≤ _; rw [← hφ_spec S₁, ← hr]; exact Submodule.map_mono h1
    · change edgeLine K c (φ_fun S₂) ≤ _; rw [← hφ_spec S₂, ← hr]; exact Submodule.map_mono h2
  have hnorm_inv : ∀ τ' : alternatingGroup (Fin c), ∃ τ : alternatingGroup (Fin c),
      L.symm.toLinearMap.comp ((deletedPermLinear K c (τ' : Perm (Fin c))).toLinearMap.comp L.toLinearMap) =
        (deletedPermLinear K c (τ : Perm (Fin c))).toLinearMap := by
    intro τ'
    have hinj_conj : Function.Injective (fun τ : alternatingGroup (Fin c) =>
        L.toLinearMap.comp ((deletedPermLinear K c (τ : Perm (Fin c))).toLinearMap.comp L.symm.toLinearMap)) := by
      intro a b hab
      apply Subtype.ext
      apply hinj_del
      apply LinearEquiv.ext; intro x
      have hL := congrArg (fun f : DeletedPermModule K c →ₗ[K] DeletedPermModule K c =>
        L.symm.toLinearMap.comp (f.comp L.toLinearMap)) hab
      have hx := congrArg (fun f : DeletedPermModule K c →ₗ[K] DeletedPermModule K c => f x) hL
      simpa using hx
    let c_map : alternatingGroup (Fin c) → alternatingGroup (Fin c) :=
      fun τ => Classical.choose (hnorm τ)
    have hc_inj : Function.Injective c_map := by
      intro a b hab
      apply hinj_conj
      dsimp only
      rw [Classical.choose_spec (hnorm a), Classical.choose_spec (hnorm b)]
      exact congrArg (fun t : alternatingGroup (Fin c) =>
        (deletedPermLinear K c (t : Perm (Fin c))).toLinearMap) hab
    obtain ⟨τ, hτ⟩ := (Finite.injective_iff_bijective.1 hc_inj).2 τ'
    refine ⟨τ, ?_⟩
    have hspec := Classical.choose_spec (hnorm τ)
    have hτ' : Classical.choose (hnorm τ) = τ' := hτ
    rw [hτ'] at hspec
    rw [← hspec]
    apply LinearMap.ext; intro x
    simp
  have hφ_adj : ∀ {S₁ S₂}, (johnsonGraph (Fin c) 2).Adj (φ_equiv S₁) (φ_equiv S₂) ↔
      (johnsonGraph (Fin c) 2).Adj S₁ S₂ := by
    intro S₁ S₂
    refine ⟨fun hadj => ?_, hφ_iso_fwd⟩
    obtain ⟨hne', τ', hτ'3, h1', h2'⟩ := (hadj_iff (φ_equiv S₁) (φ_equiv S₂)).1 hadj
    obtain ⟨⟨τ, hτsign⟩, hL_inv⟩ := hnorm_inv ⟨τ', hτ'3.sign⟩
    have hdiff_inv : diffMap K c τ = L.symm.toLinearMap.comp ((diffMap K c τ').comp L.toLinearMap) := by
      apply LinearMap.ext; intro x
      have hx := congrArg (fun f : DeletedPermModule K c →ₗ[K] DeletedPermModule K c => f x) hL_inv
      simp only [diffMap, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
        LinearEquiv.coe_coe] at hx ⊢
      rw [← hx]; simp
    have hr_inv : Submodule.map L.symm.toLinearMap (LinearMap.range (diffMap K c τ')) =
        LinearMap.range (diffMap K c τ) := by
      rw [hdiff_inv, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    have hfin : Module.finrank K (LinearMap.range (diffMap K c τ)) = 2 := by
      rw [← hr_inv, LinearEquiv.finrank_map_eq, (diffMap_threeCycle_range (by omega) hτ'3).1]
    have hτ3_pow : τ ^ 3 = 1 := by
      apply hinj_del
      rw [map_pow, map_one]
      apply LinearEquiv.ext; intro x
      have h3' : τ' ^ 3 = 1 := hτ'3.orderOf ▸ pow_orderOf_eq_one τ'
      have hp : ∀ n : ℕ, ((deletedPermLinear K c τ) ^ n) x =
          L.symm (((deletedPermLinear K c τ') ^ n) (L x)) := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, ih]
          have hc := congrArg (fun f : DeletedPermModule K c →ₗ[K] DeletedPermModule K c =>
            f (L.symm (((deletedPermLinear K c τ') ^ n) (L x)))) hL_inv
          simpa using hc.symm
      have hfx := hp 3
      rw [← map_pow (deletedPermLinear K c) τ', h3', map_one] at hfx
      simpa using hfx
    have hτ_ne1 : τ ≠ 1 := by
      intro h1
      have hτ1 : (⟨τ, hτsign⟩ : alternatingGroup (Fin c)) = 1 := Subtype.ext h1
      rw [hτ1, OneMemClass.coe_one, map_one] at hL_inv
      have heq_id : deletedPermLinear K c τ' = 1 := by
        apply LinearEquiv.ext; intro x
        have hx := congrArg (fun f : DeletedPermModule K c →ₗ[K] DeletedPermModule K c =>
          L.toLinearMap.comp (f.comp L.symm.toLinearMap)) hL_inv
        have hx' := congrArg (fun f : DeletedPermModule K c →ₗ[K] DeletedPermModule K c => f x) hx
        simpa using hx'
      exact hτ'3.ne_one (hinj_del (by rwa [map_one]))
    have hord : orderOf τ = 3 := by
      rcases (Nat.dvd_prime Nat.prime_three).1 (orderOf_dvd_of_pow_eq_one hτ3_pow) with h1 | h3
      · exact False.elim (hτ_ne1 (orderOf_eq_one_iff.1 h1))
      · exact h3
    have hτ3 : τ.IsThreeCycle := by
      by_contra hnot3
      have := three_le_finrank_diffMap_of_order_three (K := K) hc hord hnot3
      omega
    refine (hadj_iff S₁ S₂).2 ⟨fun h => hne' (congrArg φ_equiv h), τ, hτ3, ?_, ?_⟩
    · have hmap : Submodule.map L.symm.toLinearMap (edgeLine K c (φ_equiv S₁)) = edgeLine K c S₁ := by
        change Submodule.map L.symm.toLinearMap (edgeLine K c (φ_fun S₁)) = _
        rw [← hφ_spec S₁]
        ext x; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
        · intro hx; exact ⟨L x, ⟨x, hx, rfl⟩, by simp⟩
      rw [← hmap, ← hr_inv]
      exact Submodule.map_mono h1'
    · have hmap : Submodule.map L.symm.toLinearMap (edgeLine K c (φ_equiv S₂)) = edgeLine K c S₂ := by
        change Submodule.map L.symm.toLinearMap (edgeLine K c (φ_fun S₂)) = _
        rw [← hφ_spec S₂]
        ext x; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
        · intro hx; exact ⟨L x, ⟨x, hx, rfl⟩, by simp⟩
      rw [← hmap, ← hr_inv]
      exact Submodule.map_mono h2'
  let φ : johnsonGraph (Fin c) 2 ≃g johnsonGraph (Fin c) 2 :=
    { toEquiv := φ_equiv
      map_rel_iff' := @hφ_adj }
  obtain ⟨σ, hσ⟩ := whitneyLineGraph_proved c (by omega) φ
  let L₀ : DeletedPermModule K c ≃ₗ[K] DeletedPermModule K c :=
    L.trans (deletedPermLinear K c σ).symm
  have hL₀_edge : ∀ a b : Fin c, a ≠ b →
      ∃ c_ab : Kˣ, L₀ (mk_e K c a b) = (c_ab : K) • mk_e K c a b := by
    intro a b hab
    let S : {S : Finset (Fin c) // S.card = 2} := ⟨{a, b}, Finset.card_pair hab⟩
    have hφS : (φ S).1 = {σ a, σ b} := by
      rw [hσ S]; ext z; simp [S]
    have hL_mem : L (mk_e K c a b) ∈ edgeLine K c (φ S) := by
      change L (mk_e K c a b) ∈ edgeLine K c (φ_fun S)
      rw [← hφ_spec S]
      exact Submodule.mem_map_of_mem
        (by rw [edgeLine_eq_span_singleton hab rfl]; exact Submodule.mem_span_singleton_self _)
    rw [edgeLine_eq_span_singleton (σ.injective.ne hab) hφS, Submodule.mem_span_singleton] at hL_mem
    obtain ⟨α, hα⟩ := hL_mem
    have hα0 : α ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hα
      exact mk_e_ne_zero (by omega) hab (L.injective (hα.symm.trans L.map_zero.symm))
    refine ⟨Units.mk0 α hα0, ?_⟩
    change (deletedPermLinear K c σ).symm (L (mk_e K c a b)) = α • mk_e K c a b
    rw [← hα, map_smul]
    congr 1
    change ((deletedPermLinear K c σ)⁻¹) (mk_e K c (σ a) (σ b)) = mk_e K c a b
    rw [← map_inv (deletedPermLinear K c) σ, deletedPermLinear_mk_e]
    simp
  obtain ⟨u, hu_eq⟩ := deletedPerm_scalar_of_fix_edges hc L₀ hL₀_edge
  refine ⟨u, σ, fun x => ?_⟩
  have hx := hu_eq x
  change (deletedPermLinear K c σ).symm (L x) = (u : K) • x at hx
  have hL := congrArg (deletedPermLinear K c σ) hx
  rw [LinearEquiv.apply_symm_apply, map_smul] at hL
  exact hL

/-- Any `L ∈ GL(DeletedPermModule K c)` (`7 ≤ c`) commuting with `deletedPermLinear '' A_c`
is a scalar `u • id`. -/
theorem centralizer_deletedPerm_le_scalars {K : Type*} [Field K] {c : ℕ} (hc : 7 ≤ c)
    (L : DeletedPermModule K c ≃ₗ[K] DeletedPermModule K c)
    (hcomm : ∀ τ : alternatingGroup (Fin c),
      L.toLinearMap.comp (deletedPermLinear K c (τ : Perm (Fin c))).toLinearMap =
        (deletedPermLinear K c (τ : Perm (Fin c))).toLinearMap.comp L.toLinearMap) :
    ∃ u : Kˣ, ∀ x, L x = (u : K) • x := by
  classical
  have hnorm : ∀ τ : alternatingGroup (Fin c), ∃ τ' : alternatingGroup (Fin c),
      L.toLinearMap.comp ((deletedPermLinear K c (τ : Perm (Fin c))).toLinearMap.comp L.symm.toLinearMap) =
        (deletedPermLinear K c (τ' : Perm (Fin c))).toLinearMap := by
    intro τ
    refine ⟨τ, ?_⟩
    apply LinearMap.ext; intro x
    have hc1 := congrArg (fun f : DeletedPermModule K c →ₗ[K] DeletedPermModule K c => f (L.symm x)) (hcomm τ)
    simpa using hc1
  obtain ⟨u, σ, hL⟩ := deletedPerm_normalizer_hom hc L hnorm
  have hσ_comm : ∀ τ : Perm (Fin c), τ.IsThreeCycle → σ * τ = τ * σ := by
    intro τ hτ
    apply deletedPermLinear_inj (K := K) hc
    rw [map_mul, map_mul]
    apply LinearEquiv.ext; intro x
    have h1 := congrArg (fun f : DeletedPermModule K c →ₗ[K] DeletedPermModule K c => f x)
      (hcomm ⟨τ, hτ.sign⟩)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hL, map_smul] at h1
    exact smul_right_injective (DeletedPermModule K c) u.ne_zero h1
  have hσ_id : σ = 1 := by
    apply Perm.ext; intro i
    by_contra hne
    have hlt1 : ({i, σ i} : Finset (Fin c)).card < (Finset.univ : Finset (Fin c)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; have c1 := Finset.card_le_two (a := i) (b := σ i); omega
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt1
    have hlt2 : ({i, σ i, k} : Finset (Fin c)).card < (Finset.univ : Finset (Fin c)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      have c1 := Finset.card_insert_le i {σ i, k}
      have c2 := Finset.card_le_two (a := σ i) (b := k)
      omega
    obtain ⟨l, -, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
    have hik : i ≠ k := fun h => hk (h ▸ by simp)
    have hil : i ≠ l := fun h => hl (h ▸ by simp)
    have hkl : k ≠ l := fun h => hl (h ▸ by simp)
    have hsk : σ i ≠ k := fun h => hk (h ▸ by simp)
    have hsl : σ i ≠ l := fun h => hl (h ▸ by simp)
    let τ := Equiv.swap i k * Equiv.swap i l
    have hτ : τ.IsThreeCycle := Equiv.Perm.isThreeCycle_swap_mul_swap_same hik hil hkl
    have heq := congrArg (fun p : Perm (Fin c) => p i) (hσ_comm τ hτ)
    have h1 : (σ * τ) i = σ l := by
      rw [Perm.mul_apply]
      dsimp [τ]
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hil.symm hkl.symm]
    have h2 : (τ * σ) i = σ i := by
      have hne' : σ i ≠ i := hne
      rw [Perm.mul_apply]
      dsimp [τ]
      rw [Equiv.swap_apply_of_ne_of_ne hne' hsl,
        Equiv.swap_apply_of_ne_of_ne hne' hsk]
    exact hil (σ.injective (h1.symm.trans (heq.trans h2))).symm
  subst hσ_id
  exact ⟨u, fun x => by simpa using hL x⟩

end DeletedPermNorm

end OrderAndClassS

/-! ### Part 2b.2b: Centralizers in `PΓL` and derived-core invariance lemmas -/

section CentralizersAndCores

open Classical

/-- Determinant of a rank-one unipotent operator `id + φ ⊗ u` (`φ u = 0`) is `1`. -/
theorem det_one_add_smulRight_eq_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (u : V) (φ : V →ₗ[K] K) (hφ : φ u = 0) :
    LinearMap.det (LinearMap.id + φ.smulRight u) = 1 := by
  by_cases hu : u = 0
  · subst hu
    have hsm : φ.smulRight (0 : V) = 0 := by ext x; simp
    rw [hsm, add_zero, LinearMap.det_id]
  · let W : Submodule K V := K ∙ u
    obtain ⟨C, hWC⟩ := Submodule.exists_isCompl W
    let bC := Module.finBasis K C
    let I := Unit ⊕ Fin (Module.finrank K C)
    let vec : I → V := Sum.elim (fun _ => u) (fun j => (bC j).1)
    have hlin : LinearIndependent K vec := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hW_mem : g (Sum.inl ()) • u ∈ W := Submodule.smul_mem W _ (Submodule.mem_span_singleton_self u)
      have hC_mem : (∑ j : Fin (Module.finrank K C), g (Sum.inr j) • (bC j).1) ∈ C :=
        C.sum_mem fun j _ => C.smul_mem _ (bC j).2
      have hsum_eq : g (Sum.inl ()) • u + ∑ j : Fin (Module.finrank K C), g (Sum.inr j) • (bC j).1 = 0 := by
        rw [Fintype.sum_sum_type, Finset.univ_unique] at hg
        simpa [vec] using hg
      have hCw : -(g (Sum.inl ()) • u) = ∑ j : Fin (Module.finrank K C), g (Sum.inr j) • (bC j).1 :=
        eq_comm.1 (eq_neg_of_add_eq_zero_right hsum_eq)
      have hw0 : g (Sum.inl ()) • u = 0 := by
        have hmemC : g (Sum.inl ()) • u ∈ C := by
          rw [← neg_neg (g (Sum.inl ()) • u), hCw]
          exact C.neg_mem hC_mem
        exact hWC.disjoint.le_bot ⟨hW_mem, hmemC⟩
      have hC0 : (∑ j : Fin (Module.finrank K C), g (Sum.inr j) • bC j) = 0 := by
        apply Subtype.ext
        have : (∑ j : Fin (Module.finrank K C), g (Sum.inr j) • (bC j).1) = 0 := by
          rw [← hCw, hw0, neg_zero]
        simpa [Submodule.coe_sum] using this
      have hg0 : g (Sum.inl ()) = 0 := (smul_eq_zero.1 hw0).resolve_right hu
      have hgj : ∀ j : Fin (Module.finrank K C), g (Sum.inr j) = 0 :=
        Fintype.linearIndependent_iff.1 bC.linearIndependent _ hC0
      rintro (⟨⟩ | j)
      · exact hg0
      · exact hgj j
    have hsp : ⊤ ≤ Submodule.span K (Set.range vec) := by
      intro x _
      have hx : x ∈ W ⊔ C := by rw [hWC.sup_eq_top]; trivial
      obtain ⟨w, hw, c, hc, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hw
      have hw_sp : w ∈ Submodule.span K (Set.range vec) := by
        rw [← hr]
        exact Submodule.smul_mem _ r (Submodule.subset_span ⟨Sum.inl (), rfl⟩)
      have hc_sp : c ∈ Submodule.span K (Set.range vec) := by
        have hcC : (⟨c, hc⟩ : C) ∈ Submodule.span K (Set.range bC) := by
          rw [bC.span_eq]; trivial
        have hmap : Submodule.map C.subtype (Submodule.span K (Set.range bC)) ≤
            Submodule.span K (Set.range vec) := by
          rw [Submodule.map_span, Submodule.span_le]
          rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
          exact Submodule.subset_span ⟨Sum.inr j, rfl⟩
        exact hmap ⟨⟨c, hc⟩, hcC, rfl⟩
      exact Submodule.add_mem _ hw_sp hc_sp
    let b : Module.Basis I K V := Module.Basis.mk hlin hsp
    let i₀ : I := Sum.inl ()
    have hb0 : b i₀ = u := by
      change Module.Basis.mk hlin hsp (Sum.inl ()) = u
      rw [Module.Basis.mk_apply]
      rfl
    let f : V →ₗ[K] V := LinearMap.id + φ.smulRight u
    rw [← LinearMap.det_toMatrix b f]
    let M : Matrix I I K := LinearMap.toMatrix b b f
    have hM_row : ∀ i : I, i ≠ i₀ → M i = (1 : Matrix I I K) i := by
      intro i hi
      ext j
      dsimp only [M, f]
      rw [LinearMap.toMatrix_apply, LinearMap.add_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
        ← hb0, Module.Basis.repr_self, Module.Basis.repr_self]
      simp [Finsupp.single_apply, Matrix.one_apply, hi.symm, eq_comm]
    have hM_eq_upd : M = (1 : Matrix I I K).updateRow i₀
        ((1 : Matrix I I K) i₀ + ∑ j ∈ Finset.univ.erase i₀, φ (b j) • (1 : Matrix I I K) j) := by
      ext i j
      by_cases hi : i = i₀
      · subst hi
        rw [Matrix.updateRow_self]
        dsimp only [M, f]
        rw [LinearMap.toMatrix_apply, LinearMap.add_apply, LinearMap.id_apply,
          LinearMap.smulRight_apply, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
          ← hb0, Module.Basis.repr_self, Module.Basis.repr_self]
        simp only [Finsupp.single_apply, smul_eq_mul, mul_one, Pi.add_apply,
          Pi.smul_apply, Finset.sum_apply, Matrix.one_apply]
        have hsum : (∑ k ∈ Finset.univ.erase i₀, φ (b k) * (if k = j then (1 : K) else 0)) =
            φ (b j) := by
          by_cases hj : j = i₀
          · subst hj
            have hzero : ∀ k ∈ Finset.univ.erase i₀, φ (b k) * (if k = i₀ then (1 : K) else 0) = 0 := by
              intro k hk
              have hne : k ≠ i₀ := Finset.ne_of_mem_erase hk
              simp [hne]
            rw [Finset.sum_eq_zero hzero, hb0, hφ]
          · have hj_mem : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩
            rw [Finset.sum_eq_single j (fun k _ hkj => by simp [hkj]) (fun h => absurd hj_mem h)]
            simp
        simp only [hsum]
        by_cases hji : j = i₀
        · subst hji; simp
        · by_cases hij' : i₀ = j
          · exact absurd hij'.symm hji
          · simp only [hji, hij', ↓reduceIte, zero_add, mul_one]
      · rw [Matrix.updateRow_ne hi]
        exact congrFun (hM_row i hi) j
    have hind : ∀ t : Finset I, i₀ ∉ t →
        Matrix.det ((1 : Matrix I I K).updateRow i₀
          ((1 : Matrix I I K) i₀ + ∑ j ∈ t, φ (b j) • (1 : Matrix I I K) j)) = 1 := by
      intro t ht
      induction t using Finset.induction_on with
      | empty => simp
      | @insert k s hks ih =>
        have hik : i₀ ≠ k := fun h => ht (h ▸ Finset.mem_insert_self _ _)
        have hts : i₀ ∉ s := fun h => ht (Finset.mem_insert_of_mem h)
        rw [Finset.sum_insert hks]
        have hadd : (1 : Matrix I I K) i₀ + (φ (b k) • (1 : Matrix I I K) k +
            ∑ j ∈ s, φ (b j) • (1 : Matrix I I K) j) =
            ((1 : Matrix I I K) i₀ + ∑ j ∈ s, φ (b j) • (1 : Matrix I I K) j) +
              φ (b k) • (1 : Matrix I I K) k := by abel
        rw [hadd, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, ih hts]
        have hzero_det : Matrix.det ((1 : Matrix I I K).updateRow i₀ ((1 : Matrix I I K) k)) = 0 :=
          Matrix.det_zero_of_row_eq hik (by funext j; simp [hik.symm])
        rw [hzero_det, mul_zero, add_zero]
    change M.det = 1
    rw [hM_eq_upd]
    exact hind (Finset.univ.erase i₀) (Finset.notMem_erase i₀ Finset.univ)

private def unipotentTransvEquiv {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (u : V) (φ : V →ₗ[K] K) (hφ : φ u = 0) : V ≃ₗ[K] V :=
  { toLinearMap := LinearMap.id + φ.smulRight u
    invFun := fun x => x - φ x • u
    left_inv := fun x => by
      change (x + φ x • u) - φ (x + φ x • u) • u = x
      rw [map_add, map_smul, smul_eq_mul, hφ, mul_zero, add_zero, add_sub_cancel_right]
    right_inv := fun x => by
      change (x - φ x • u) + φ (x - φ x • u) • u = x
      rw [map_sub, map_smul, smul_eq_mul, hφ, mul_zero, sub_zero, sub_add_cancel] }

private lemma unipotentTransvEquiv_mem_SLV {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (u : V) (φ : V →ₗ[K] K) (hφ : φ u = 0) :
    (unipotentTransvEquiv u φ hφ).toEquiv ∈ SLV K V := by
  refine ⟨unipotentTransvEquiv u φ hφ, ?_, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker, ← Units.val_inj, Units.val_one, LinearEquiv.coe_det]
  exact det_one_add_smulRight_eq_one u φ hφ

/-- A semilinear map `g ∈ ΓL(V)` (`dim V ≥ 2`) that stabilizes every `1`-dimensional subspace
`K ∙ u` is a scalar multiplication `c • id`. -/
theorem gammaL_scalar_of_fixes_lines {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (hd : 2 ≤ Module.finrank K V) {g : Perm V} (hg : g ∈ GammaL K V)
    (hlines : ∀ u : V, ∃ c : K, g u = c • u) :
    g ∈ (scalarHom K V).range.map (GammaL K V).subtype := by
  obtain ⟨σ, ha, hs⟩ := hg
  have htwo_lin_indep : ∃ v₁ v₂ : V, LinearIndependent K ![v₁, v₂] := by
    have b := Module.finBasis K V
    let i₀ : Fin (Module.finrank K V) := ⟨0, by omega⟩
    let i₁ : Fin (Module.finrank K V) := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
    have hcomp : LinearIndependent K (b ∘ ![i₀, i₁]) :=
      b.linearIndependent.comp ![i₀, i₁] (fun a₁ a₂ ha_eq => by
        fin_cases a₁ <;> fin_cases a₂ <;> first | rfl | exact (h01 ha_eq).elim | exact (h01.symm ha_eq).elim)
    rw [show b ∘ ![i₀, i₁] = ![b i₀, b i₁] from funext fun i => by fin_cases i <;> rfl] at hcomp
    exact ⟨b i₀, b i₁, hcomp⟩
  obtain ⟨v₁, v₂, hlin⟩ := htwo_lin_indep
  have h12_eq : ∀ u w : V, LinearIndependent K ![u, w] →
      ∃ c : Kˣ, g u = (c : K) • u ∧ g w = (c : K) • w := by
    intro u w hli
    obtain ⟨cu, hcu⟩ := hlines u
    obtain ⟨cw, hcw⟩ := hlines w
    obtain ⟨cs, hcs⟩ := hlines (u + w)
    have hsum : (cu - cs) • u + (cw - cs) • w = 0 := by
      have h1 : g (u + w) = g u + g w := ha u w
      rw [hcs, hcu, hcw] at h1
      calc (cu - cs) • u + (cw - cs) • w
          = (cu • u + cw • w) - cs • (u + w) := by module
        _ = 0 := by rw [← h1, sub_self]
    have hcomb := Fintype.linearIndependent_iff.1 hli
      (fun i => if i = 0 then cu - cs else cw - cs) (by rw [Fin.sum_univ_two]; exact hsum)
    have hu_eq_cs : cu = cs := sub_eq_zero.1 (by simpa using hcomb 0)
    have hw_eq_cs : cw = cs := sub_eq_zero.1 (by simpa using hcomb 1)
    have hu0 : u ≠ 0 := hli.ne_zero 0
    have hcs0 : cs ≠ 0 := by
      rintro rfl
      have : g u = g 0 := by rw [hcu, hu_eq_cs, zero_smul, GammaL_map_zero K V ⟨σ, ha, hs⟩]
      exact hu0 (g.injective this)
    refine ⟨Units.mk0 cs hcs0, ?_, ?_⟩
    · rw [hcu, hu_eq_cs]; rfl
    · rw [hcw, hw_eq_cs]; rfl
  obtain ⟨c, hc1, hc2⟩ := h12_eq v₁ v₂ hlin
  have hv1_ne : v₁ ≠ 0 := hlin.ne_zero 0
  haveI : Nontrivial V := ⟨⟨v₁, 0, hv1_ne⟩⟩
  have hσ_id : ∀ a : K, σ a = a := by
    intro a
    obtain ⟨ca, hca⟩ := hlines (a • v₁ + v₂)
    have heq : (σ a * (c : K) - ca * a) • v₁ + ((c : K) - ca) • v₂ = 0 := by
      have h1 : g (a • v₁ + v₂) = σ a • g v₁ + g v₂ := by rw [ha, hs]
      rw [hca, hc1, hc2] at h1
      calc (σ a * (c : K) - ca * a) • v₁ + ((c : K) - ca) • v₂
          = (σ a • ((c : K) • v₁) + (c : K) • v₂) - ca • (a • v₁ + v₂) := by module
        _ = 0 := by rw [← h1, sub_self]
    have hcomb := Fintype.linearIndependent_iff.1 hlin
      (fun i => if i = 0 then σ a * (c : K) - ca * a else (c : K) - ca)
      (by rw [Fin.sum_univ_two]; exact heq)
    have hca_eq : (c : K) = ca := sub_eq_zero.1 (by simpa using hcomb 1)
    have hσ_eq : σ a * (c : K) = ca * a := sub_eq_zero.1 (by simpa using hcomb 0)
    rw [← hca_eq, mul_comm (c : K) a] at hσ_eq
    exact mul_right_cancel₀ c.ne_zero hσ_eq
  have hall : ∀ u : V, g u = (c : K) • u := by
    intro u
    by_cases hu0 : u = 0
    · subst hu0; rw [smul_zero, GammaL_map_zero K V ⟨σ, ha, hs⟩]
    · by_cases hdep : ∃ a : K, u = a • v₁
      · obtain ⟨a, rfl⟩ := hdep
        rw [hs, hσ_id, hc1, smul_comm]
      · have hli : LinearIndependent K ![v₁, u] := by
          rw [Fintype.linearIndependent_iff]
          intro f hf
          rw [Fin.sum_univ_two] at hf
          by_cases hf1 : f 1 = 0
          · rw [hf1, zero_smul, add_zero] at hf
            have hf0 : f 0 = 0 := (smul_eq_zero.1 hf).resolve_right hv1_ne
            intro i; fin_cases i <;> assumption
          · exfalso
            refine hdep ⟨-(f 1)⁻¹ * f 0, ?_⟩
            have h1 : f 1 • u = -(f 0 • v₁) := eq_neg_of_add_eq_zero_right hf
            have h2 := congrArg ((f 1)⁻¹ • ·) h1
            rw [smul_smul, inv_mul_cancel₀ hf1, one_smul, smul_neg, smul_smul] at h2
            rw [h2]; module
        obtain ⟨c', hc'1, hc'u⟩ := h12_eq v₁ u hli
        have hcc' : (c : K) = (c' : K) := by
          have : ((c : K) - (c' : K)) • v₁ = 0 := by rw [sub_smul, ← hc1, ← hc'1, sub_self]
          exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hv1_ne)
        rw [hc'u, ← hcc']
  refine ⟨scalarHom K V c, ⟨c, rfl⟩, Equiv.ext fun x => ?_⟩
  exact (hall x).symm

/-- If `X ≤ GL(V)` is perfect (`⁅X, X⁆ = X`) and only scalar matrices centralize `X`, then the
centralizer of `proj(X)` in `PΓL(V)` is trivial. -/
theorem centralizer_in_PGammaL_eq_bot {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Nontrivial V] (hd : 2 ≤ Module.finrank K V)
    (X : Subgroup (Perm V)) (hX_le : X ≤ GLV K V) (hX_perf : ⁅X, X⁆ = X)
    (hX_cent : ∀ g ∈ GammaL K V, (∀ x ∈ X, g * x = x * g) →
      g ∈ (scalarHom K V).range.map (GammaL K V).subtype)
    {g : GammaL K V}
    (hg : ∀ x : GammaL K V, (x : Perm V) ∈ X →
      projHom K V g * projHom K V x = projHom K V x * projHom K V g) :
    projHom K V g = 1 := by
  have hconj_sc : ∀ x : Perm V, x ∈ X →
      ∃ c : Kˣ, (g : Perm V) * x * (g : Perm V)⁻¹ = (scalarHom K V c : Perm V) * x := by
    intro x hx
    let x' : GammaL K V := ⟨x, GLV_le_GammaL K V (hX_le hx)⟩
    have hker : g * x' * g⁻¹ * x'⁻¹ ∈ (projHom K V).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv]
      have hcomm := hg x' hx
      calc projHom K V g * projHom K V x' * (projHom K V g)⁻¹ * (projHom K V x')⁻¹
          = (projHom K V x' * projHom K V g) * (projHom K V g)⁻¹ * (projHom K V x')⁻¹ := by
            rw [hcomm]
        _ = 1 := by group
    rw [gammaL_ker_projHom_eq_scalars hd] at hker
    obtain ⟨c, hc⟩ := hker
    refine ⟨c, ?_⟩
    have hval : (scalarHom K V c : Perm V) = ((g * x' * g⁻¹ * x'⁻¹ : GammaL K V) : Perm V) :=
      congrArg (fun z : GammaL K V => (z : Perm V)) hc
    have hval' : (scalarHom K V c : Perm V) =
        (g : Perm V) * x * (g : Perm V)⁻¹ * x⁻¹ := by simpa [x'] using hval
    calc (g : Perm V) * x * (g : Perm V)⁻¹
        = ((g : Perm V) * x * (g : Perm V)⁻¹ * x⁻¹) * x := by group
      _ = (scalarHom K V c : Perm V) * x := by rw [hval']
  have hcomm_commutator : ∀ x₁ x₂ : Perm V, x₁ ∈ X → x₂ ∈ X →
      (g : Perm V) * ⁅x₁, x₂⁆ = ⁅x₁, x₂⁆ * (g : Perm V) := by
    intro x₁ x₂ hx₁ hx₂
    obtain ⟨c₁, hc₁⟩ := hconj_sc x₁ hx₁
    obtain ⟨c₂, hc₂⟩ := hconj_sc x₂ hx₂
    obtain ⟨L₁, hL₁⟩ := hX_le hx₁
    obtain ⟨L₂, hL₂⟩ := hX_le hx₂
    have hL1_app : ∀ w : V, x₁ w = L₁ w := fun w => by rw [← hL₁]; rfl
    have hL2_app : ∀ w : V, x₂ w = L₂ w := fun w => by rw [← hL₂]; rfl
    have hc1v : ∀ v : V, ((g : Perm V) * x₁ * (g : Perm V)⁻¹) v = (c₁ : K) • L₁ v := fun v => by
      rw [hc₁, Perm.mul_apply, hL1_app]; rfl
    have hc2v : ∀ v : V, ((g : Perm V) * x₂ * (g : Perm V)⁻¹) v = (c₂ : K) • L₂ v := fun v => by
      rw [hc₂, Perm.mul_apply, hL2_app]; rfl
    have hL1_inv : ∀ w : V, x₁⁻¹ w = L₁.symm w := fun w => by
      apply x₁.injective; rw [perm_apply_inv_self, hL1_app, LinearEquiv.apply_symm_apply]
    have hL2_inv : ∀ w : V, x₂⁻¹ w = L₂.symm w := fun w => by
      apply x₂.injective; rw [perm_apply_inv_self, hL2_app, LinearEquiv.apply_symm_apply]
    have hc1i : ∀ v : V, ((g : Perm V) * x₁⁻¹ * (g : Perm V)⁻¹) v = (c₁⁻¹ : K) • L₁.symm v := by
      intro v
      have hx1_inv : (g : Perm V) * x₁⁻¹ * (g : Perm V)⁻¹ = ((g : Perm V) * x₁ * (g : Perm V)⁻¹)⁻¹ := by
        group
      rw [hx1_inv]
      apply (((g : Perm V) * x₁ * (g : Perm V)⁻¹)).injective
      rw [perm_apply_inv_self, hc1v, L₁.map_smul, smul_smul]
      change v = ((c₁ : K) * (c₁ : K)⁻¹) • L₁ (L₁.symm v)
      rw [mul_inv_cancel₀ c₁.ne_zero, one_smul, LinearEquiv.apply_symm_apply]
    have hc2i : ∀ v : V, ((g : Perm V) * x₂⁻¹ * (g : Perm V)⁻¹) v = (c₂⁻¹ : K) • L₂.symm v := by
      intro v
      have hx2_inv : (g : Perm V) * x₂⁻¹ * (g : Perm V)⁻¹ = ((g : Perm V) * x₂ * (g : Perm V)⁻¹)⁻¹ := by
        group
      rw [hx2_inv]
      apply (((g : Perm V) * x₂ * (g : Perm V)⁻¹)).injective
      rw [perm_apply_inv_self, hc2v, L₂.map_smul, smul_smul]
      change v = ((c₂ : K) * (c₂ : K)⁻¹) • L₂ (L₂.symm v)
      rw [mul_inv_cancel₀ c₂.ne_zero, one_smul, LinearEquiv.apply_symm_apply]
    have hconj_eq : (g : Perm V) * ⁅x₁, x₂⁆ * (g : Perm V)⁻¹ = ⁅x₁, x₂⁆ := by
      ext v
      have hdecomp : (g : Perm V) * ⁅x₁, x₂⁆ * (g : Perm V)⁻¹ =
          ((g : Perm V) * x₁ * (g : Perm V)⁻¹) * ((g : Perm V) * x₂ * (g : Perm V)⁻¹) *
          ((g : Perm V) * x₁⁻¹ * (g : Perm V)⁻¹) * ((g : Perm V) * x₂⁻¹ * (g : Perm V)⁻¹) := by
        rw [commutatorElement_def]; group
      rw [hdecomp, commutatorElement_def]
      simp only [Perm.mul_apply, hc1v, hc2v, hc1i, hc2i, hL1_app, hL2_app, hL1_inv, hL2_inv,
        map_smul, smul_smul, Units.val_inv_eq_inv_val]
      have hs : (c₁ : K) * ((c₂ : K) * ((c₁ : K)⁻¹ * (c₂ : K)⁻¹)) = 1 := by
        calc (c₁ : K) * ((c₂ : K) * ((c₁ : K)⁻¹ * (c₂ : K)⁻¹))
            = ((c₁ : K) * (c₁ : K)⁻¹) * ((c₂ : K) * (c₂ : K)⁻¹) := by ring
          _ = 1 := by
            rw [mul_inv_cancel₀ c₁.ne_zero, mul_inv_cancel₀ c₂.ne_zero, mul_one]
      rw [hs, one_smul]
    calc (g : Perm V) * ⁅x₁, x₂⁆ = ((g : Perm V) * ⁅x₁, x₂⁆ * (g : Perm V)⁻¹) * (g : Perm V) := by
          group
      _ = ⁅x₁, x₂⁆ * (g : Perm V) := by rw [hconj_eq]
  have hg_comm : ∀ x ∈ X, (g : Perm V) * x = x * (g : Perm V) := by
    intro x hx
    rw [← hX_perf] at hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hy
      exact hcomm_commutator a b ha hb
    | one => simp
    | mul y₁ y₂ _ _ h₁ h₂ =>
      calc (g : Perm V) * (y₁ * y₂) = ((g : Perm V) * y₁) * y₂ := by group
        _ = (y₁ * (g : Perm V)) * y₂ := by rw [h₁]
        _ = y₁ * ((g : Perm V) * y₂) := by group
        _ = y₁ * (y₂ * (g : Perm V)) := by rw [h₂]
        _ = (y₁ * y₂) * (g : Perm V) := by group
    | inv y _ h₁ =>
      calc (g : Perm V) * y⁻¹ = (y * (g : Perm V)⁻¹)⁻¹ := by group
        _ = ((g : Perm V)⁻¹ * y)⁻¹ := by
            have : y * (g : Perm V)⁻¹ = (g : Perm V)⁻¹ * y := by
              calc y * (g : Perm V)⁻¹ = (g : Perm V)⁻¹ * ((g : Perm V) * y) * (g : Perm V)⁻¹ := by group
                _ = (g : Perm V)⁻¹ * (y * (g : Perm V)) * (g : Perm V)⁻¹ := by rw [h₁]
                _ = (g : Perm V)⁻¹ * y := by group
            rw [this]
        _ = y⁻¹ * (g : Perm V) := by group
  obtain ⟨g', ⟨c, rfl⟩, hc⟩ := hX_cent g g.2 hg_comm
  have hc' : g = scalarHom K V c := Subtype.ext hc.symm
  rw [hc', ← MonoidHom.mem_ker, gammaL_ker_projHom_eq_scalars hd]
  exact ⟨c, rfl⟩

/-- Any `g ∈ ΓL(V)` (`dim V ≥ 2`) commuting with `SL(V)` is a scalar `c • id`. -/
theorem centralizer_SLV_le_scalars {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (hd : 2 ≤ Module.finrank K V) {g : Perm V} (hg : g ∈ GammaL K V)
    (hcomm : ∀ x ∈ SLV K V, g * x = x * g) :
    g ∈ (scalarHom K V).range.map (GammaL K V).subtype := by
  refine gammaL_scalar_of_fixes_lines hd hg fun u => ?_
  by_cases hu : u = 0
  · subst hu; exact ⟨1, by rw [smul_zero, GammaL_map_zero K V hg]⟩
  · have hneq : Submodule.span K ({u} : Set V) ≠ ⊤ := by
      intro htop
      have h1 : Module.finrank K (K ∙ u) = 1 := finrank_span_singleton hu
      rw [htop, finrank_top] at h1
      omega
    let W : Submodule K V := Submodule.span K ({u} : Set V)
    have hq_nt : Nontrivial (V ⧸ W) := Submodule.Quotient.nontrivial_iff.2 hneq
    let bQ := Module.finBasis K (V ⧸ W)
    have hq_pos : 0 < Module.finrank K (V ⧸ W) := Module.finrank_pos
    let j₀ : Fin (Module.finrank K (V ⧸ W)) := ⟨0, hq_pos⟩
    let φq : (V ⧸ W) →ₗ[K] K := bQ.coord j₀
    obtain ⟨x₀, hx₀⟩ := Submodule.Quotient.mk_surjective W (bQ j₀)
    let φ : V →ₗ[K] K := φq.comp (Submodule.mkQ W)
    have hφu : φ u = 0 := by
      simp only [φ, LinearMap.comp_apply, Submodule.mkQ_apply]
      rw [(Submodule.Quotient.mk_eq_zero W).2 (Submodule.subset_span (Set.mem_singleton u)),
        map_zero]
    have hφx : φ x₀ = 1 := by
      simp only [φ, LinearMap.comp_apply, Submodule.mkQ_apply, hx₀]
      change bQ.repr (bQ j₀) j₀ = 1
      rw [Module.Basis.repr_self, Finsupp.single_eq_same]
    let T := unipotentTransvEquiv u φ hφu
    have hT_mem : T.toEquiv ∈ SLV K V := unipotentTransvEquiv_mem_SLV u φ hφu
    have hgx := congrArg (fun p : Perm V => p x₀) (hcomm T.toEquiv hT_mem)
    obtain ⟨σ, ha, _⟩ := hg
    have h1 : (g * T.toEquiv) x₀ = g x₀ + g u := by
      rw [Perm.mul_apply]
      change g (x₀ + φ x₀ • u) = g x₀ + g u
      rw [hφx, one_smul, ha]
    have h2 : (T.toEquiv * g) x₀ = g x₀ + φ (g x₀) • u := by
      rw [Perm.mul_apply]
      rfl
    rw [h1, h2] at hgx
    exact ⟨φ (g x₀), add_left_cancel hgx⟩

/-- Any `g ∈ ΓL(V)` (`dim V ≥ 2`) commuting with `Sp(V, B)` is a scalar `c • id`. -/
theorem centralizer_Sp_le_scalars {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {B : LinearMap.BilinForm K V} (hBa : B.IsAlt) (hBnd : B.Nondegenerate)
    (hd : 2 ≤ Module.finrank K V) {g : Perm V} (hg : g ∈ GammaL K V)
    (hcomm : ∀ x ∈ Sp K V B, g * x = x * g) :
    g ∈ (scalarHom K V).range.map (GammaL K V).subtype := by
  refine gammaL_scalar_of_fixes_lines hd hg fun u => ?_
  by_cases hu : u = 0
  · subst hu; exact ⟨1, by rw [smul_zero, GammaL_map_zero K V hg]⟩
  · obtain ⟨y, hy⟩ : ∃ y : V, B u y ≠ 0 := by
      by_contra h
      push Not at h
      exact hu (hBnd.1 u h)
    let x := (B u y)⁻¹ • y
    have hux : B u x = 1 := by simp [x, inv_mul_cancel₀ hy]
    let T := sympTransv B hBa u 1
    have hT_mem : T ∈ Sp K V B := sympTransv_mem_Sp B hBa u 1
    have hgx := congrArg (fun p : Perm V => p x) (hcomm T hT_mem)
    obtain ⟨σ, ha, _⟩ := hg
    have h1 : (g * T) x = g x + g u := by
      rw [Perm.mul_apply]
      change g (x + (1 * B u x) • u) = g x + g u
      rw [hux, one_mul, one_smul, ha]
    have h2 : (T * g) x = g x + B u (g x) • u := by
      rw [Perm.mul_apply]
      change g x + (1 * B u (g x)) • u = g x + B u (g x) • u
      rw [one_mul]
    rw [h1, h2] at hgx
    exact ⟨B u (g x), add_left_cancel hgx⟩

private lemma centralizer_SUV_anisotropic_fix {K V : Type*} [Field K] [Fintype K] [AddCommGroup V]
    [Module K V] {σ : K ≃+* K} (hσ_inv : σ.symm = σ) (hσ_ne : σ ≠ RingEquiv.refl K)
    {B : V → V → K} (hB : IsHermitianForm σ B) {g : Perm V} (hg : g ∈ GammaL K V)
    (h_iso_fix : ∀ u : V, B u u = 0 → ∃ c : K, g u = c • u) (lam : K) (hlam0 : lam ≠ 0)
    (hlam_tr : lam + σ lam = 0) {v x₁ x₂ : V} (hli : LinearIndependent K ![v, x₁, x₂])
    (hvx₁ : B v x₁ = 0) (hvx₂ : B v x₂ = 0) (hx₁₁ : B x₁ x₁ = 0) (hx₂₂ : B x₂ x₂ = 0)
    (hx₁₂ : B x₁ x₂ = 1) :
    ∃ a₁ α₂ : K, g v = a₁ • v + α₂ • x₂ := by
  have hx₁v : B x₁ v = 0 := by rw [hB.2.2.1, hvx₁, map_zero]
  have hx₂v : B x₂ v = 0 := by rw [hB.2.2.1, hvx₂, map_zero]
  have hx₂₁ : B x₂ x₁ = 1 := by rw [hB.2.2.1, hx₁₂, map_one]
  obtain ⟨β₁, hβ₁⟩ := (hermitian_norm_trace_surjective σ hσ_inv hσ_ne).2 (-B v v) (by
    rw [map_neg, hermitian_self_fixed hB v])
  let w₁ : V := v + x₁ + β₁ • x₂
  let w₂ : V := v + x₁ + (β₁ + lam) • x₂
  let w₁₂ : V := x₁ + lam • x₂
  have hw₁_iso : B w₁ w₁ = 0 := by
    simp only [w₁, hermitian_add_left hB, hB.1, hermitian_smul_left hB, hB.2.1,
      hvx₁, hvx₂, hx₁v, hx₁₁, hx₁₂, hx₂v, hx₂₁, hx₂₂, mul_zero, mul_one, zero_add, add_zero]
    rw [add_assoc, hβ₁, add_neg_cancel]
  have hw₂_iso : B w₂ w₂ = 0 := by
    simp only [w₂, hermitian_add_left hB, hB.1, hermitian_smul_left hB, hB.2.1,
      hvx₁, hvx₂, hx₁v, hx₁₁, hx₁₂, hx₂v, hx₂₁, hx₂₂, mul_zero, mul_one, zero_add, add_zero]
    rw [map_add]
    calc B v v + (β₁ + lam) + (σ β₁ + σ lam) = B v v + (β₁ + σ β₁) + (lam + σ lam) := by ring
      _ = B v v + (-B v v) + 0 := by rw [hβ₁, hlam_tr]
      _ = 0 := by ring
  have hw₁₂_iso : B w₁₂ w₁₂ = 0 := by
    simp only [w₁₂, hermitian_add_left hB, hB.1, hermitian_smul_left hB, hB.2.1,
      hx₁₁, hx₁₂, hx₂₁, hx₂₂, mul_zero, mul_one, zero_add, add_zero]
    exact hlam_tr
  obtain ⟨a₁, ha₁⟩ := h_iso_fix x₁ hx₁₁
  obtain ⟨a₂, ha₂⟩ := h_iso_fix x₂ hx₂₂
  obtain ⟨c₁, hc₁⟩ := h_iso_fix w₁ hw₁_iso
  obtain ⟨c₂, hc₂⟩ := h_iso_fix w₂ hw₂_iso
  obtain ⟨d₁₂, hd₁₂⟩ := h_iso_fix w₁₂ hw₁₂_iso
  obtain ⟨τ, ha, hs⟩ := hg
  have hdiff_w : g w₂ - g w₁ = τ lam • g x₂ := by
    have hw : w₂ = w₁ + lam • x₂ := by simp only [w₁, w₂]; module
    rw [hw, ha, hs]; abel
  rw [hc₁, hc₂, ha₂] at hdiff_w
  have hcoef1 : (c₂ - c₁) • v + (c₂ - c₁) • x₁ +
      (c₂ * (β₁ + lam) - c₁ * β₁ - τ lam * a₂) • x₂ = 0 := by
    have : (c₂ • w₂ - c₁ • w₁) - τ lam • (a₂ • x₂) = 0 := by rw [hdiff_w, sub_self]
    calc (c₂ - c₁) • v + (c₂ - c₁) • x₁ +
          (c₂ * (β₁ + lam) - c₁ * β₁ - τ lam * a₂) • x₂
        = (c₂ • (v + x₁ + (β₁ + lam) • x₂) - c₁ • (v + x₁ + β₁ • x₂)) -
            τ lam • (a₂ • x₂) := by module
      _ = 0 := this
  have hcomb := Fintype.linearIndependent_iff.1 hli
    (fun i => if i = 0 then c₂ - c₁ else if i = 1 then c₂ - c₁
      else c₂ * (β₁ + lam) - c₁ * β₁ - τ lam * a₂)
    (by rw [Fin.sum_univ_three]; simpa using hcoef1)
  have hc21 : c₂ = c₁ := sub_eq_zero.1 (by simpa using hcomb 0)
  have hu2_eq : c₂ * (β₁ + lam) - c₁ * β₁ = τ lam * a₂ :=
    sub_eq_zero.1 (by simpa using hcomb 2)
  rw [hc21] at hu2_eq
  have hc1_lam : c₁ * lam = τ lam * a₂ := by
    calc c₁ * lam = c₁ * (β₁ + lam) - c₁ * β₁ := by ring
      _ = τ lam * a₂ := hu2_eq
  have h12 : g w₁₂ = τ lam • g x₂ + g x₁ := by
    have hw : w₁₂ = lam • x₂ + x₁ := by simp only [w₁₂]; module
    rw [hw, ha, hs]
  rw [hd₁₂, ha₁, ha₂] at h12
  have hlin2 : LinearIndependent K ![x₁, x₂] := by
    have hcomp := hli.comp (![1, 2] : Fin 2 → Fin 3) (fun a b hab => by
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide))
    rwa [show ![v, x₁, x₂] ∘ ![1, 2] = ![x₁, x₂] from funext fun i => by fin_cases i <;> rfl] at hcomp
  have hcomb2 := Fintype.linearIndependent_iff.1 hlin2
    (fun i => if i = 0 then d₁₂ - a₁ else d₁₂ * lam - τ lam * a₂) (by
      rw [Fin.sum_univ_two]
      have : d₁₂ • (x₁ + lam • x₂) - (τ lam • (a₂ • x₂) + a₁ • x₁) = 0 := by
        rw [h12, sub_self]
      calc (d₁₂ - a₁) • x₁ + (d₁₂ * lam - τ lam * a₂) • x₂
          = d₁₂ • (x₁ + lam • x₂) - (τ lam • (a₂ • x₂) + a₁ • x₁) := by module
        _ = 0 := this)
  have hd_eq : d₁₂ = a₁ := sub_eq_zero.1 (by simpa using hcomb2 0)
  have hdl : d₁₂ * lam = τ lam * a₂ := sub_eq_zero.1 (by simpa using hcomb2 1)
  rw [hd_eq] at hdl
  have hc1_eq_a1 : c₁ = a₁ := mul_right_cancel₀ hlam0 (hc1_lam.trans hdl.symm)
  refine ⟨a₁, a₁ * β₁ - τ β₁ * a₂, ?_⟩
  have hgw₁ : g v = g w₁ - g x₁ - τ β₁ • g x₂ := by
    have hw : w₁ = v + x₁ + β₁ • x₂ := rfl
    have hadd : g w₁ = g v + g x₁ + τ β₁ • g x₂ := by rw [hw, ha, ha, hs]
    rw [hadd]; abel
  rw [hgw₁, hc₁, hc1_eq_a1, ha₁, ha₂]
  simp only [w₁]; module

/-- Any `g ∈ ΓL(V)` (`dim V ≥ 3`) commuting with `SU(V, B)` is a scalar `c • id`. -/
theorem centralizer_SUV_le_scalars {K V : Type*} [Field K] [Fintype K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] (hd : 3 ≤ Module.finrank K V)
    {σ : K ≃+* K} (hσ_inv : σ.symm = σ) (hσ_ne : σ ≠ RingEquiv.refl K)
    {B : V → V → K} (hB : IsHermitianForm σ B) {g : Perm V} (hg : g ∈ GammaL K V)
    (hcomm : ∀ x ∈ SUV K V B, g * x = x * g) :
    g ∈ (scalarHom K V).range.map (GammaL K V).subtype := by
  have hσσ : ∀ z : K, σ (σ z) = z := fun z => by
    conv_lhs => rw [← (RingEquiv.ext_iff.1 hσ_inv z)]
    exact σ.apply_symm_apply z
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : K, σ c₀ ≠ c₀ := by
    by_contra h
    push Not at h
    exact hσ_ne (RingEquiv.ext h)
  let lam : K := c₀ - σ c₀
  have hlam0 : lam ≠ 0 := sub_ne_zero.2 hc₀.symm
  have hlam_tr : lam + σ lam = 0 := by
    dsimp only [lam]
    rw [map_sub, hσσ c₀]
    ring
  have h_iso_fix : ∀ u : V, B u u = 0 → ∃ c : K, g u = c • u := by
    intro u huu
    by_cases hu0 : u = 0
    · subst hu0; exact ⟨1, by rw [smul_zero, GammaL_map_zero K V hg]⟩
    · obtain ⟨y, hy⟩ : ∃ y : V, B u y ≠ 0 := by
        by_contra h
        push Not at h
        exact hu0 (hB.2.2.2 u h)
      let x : V := (lam * B u y)⁻¹ • y
      have hux : lam * B u x = 1 := by
        dsimp only [x]
        rw [hB.2.1]
        calc lam * ((lam * B u y)⁻¹ * B u y) = (lam * B u y) * (lam * B u y)⁻¹ := by ring
          _ = 1 := mul_inv_cancel₀ (mul_ne_zero hlam0 hy)
      let φu : V →ₗ[K] K :=
        { toFun := fun z => lam * B u z
          map_add' := fun a b => by rw [hB.1, mul_add]
          map_smul' := fun r a => by simp only [RingHom.id_apply, hB.2.1, smul_eq_mul]; ring }
      have hφu : φu u = 0 := by simp [φu, huu]
      let T := unipotentTransvEquiv u φu hφu
      have hT_SLV : T.toEquiv ∈ SLV K V := unipotentTransvEquiv_mem_SLV u φu hφu
      have hT_GUV : T.toEquiv ∈ GUV K V B := by
        refine ⟨T, rfl, fun a b => ?_⟩
        change B (a + (lam * B u a) • u) (b + (lam * B u b) • u) = B a b
        have hau : B a u = σ (B u a) := hB.2.2.1 a u
        calc B (a + (lam * B u a) • u) (b + (lam * B u b) • u)
            = B (a + (lam * B u a) • u) b + (lam * B u b) * B (a + (lam * B u a) • u) u := by
                rw [hB.1, hB.2.1]
          _ = (B a b + σ (lam * B u a) * B u b) + (lam * B u b) * (B a u + σ (lam * B u a) * B u u) := by
                rw [hermitian_add_left hB, hermitian_add_left hB, hermitian_smul_left hB,
                  hermitian_smul_left hB]
          _ = B a b + (lam + σ lam) * B u b * σ (B u a) := by
                rw [huu, hau, map_mul]; ring
          _ = B a b := by rw [hlam_tr]; ring
      have hT_mem : T.toEquiv ∈ SUV K V B := ⟨hT_GUV, hT_SLV⟩
      have hgx := congrArg (fun p : Perm V => p x) (hcomm T.toEquiv hT_mem)
      obtain ⟨τ, ha, _⟩ := hg
      have h1 : (g * T.toEquiv) x = g x + g u := by
        rw [Perm.mul_apply]
        change g (x + φu x • u) = g x + g u
        have : φu x = 1 := hux
        rw [this, one_smul, ha]
      have h2 : (T.toEquiv * g) x = g x + φu (g x) • u := by
        rw [Perm.mul_apply]; rfl
      rw [h1, h2] at hgx
      exact ⟨φu (g x), add_left_cancel hgx⟩
  refine gammaL_scalar_of_fixes_lines (by omega) hg fun v => ?_
  by_cases hv0 : B v v = 0
  · exact h_iso_fix v hv0
  · let Bv_lin : V →ₗ[K] K :=
      { toFun := fun w => B v w
        map_add' := fun a b => hB.1 v a b
        map_smul' := fun r a => hB.2.1 r v a }
    let W : Submodule K V := LinearMap.ker Bv_lin
    have hW_fin : 2 ≤ Module.finrank K W := by
      have hrk := LinearMap.finrank_range_add_finrank_ker Bv_lin
      have hr_le : Module.finrank K (LinearMap.range Bv_lin) ≤ 1 := by
        calc Module.finrank K (LinearMap.range Bv_lin) ≤ Module.finrank K K :=
              Submodule.finrank_le _
          _ = 1 := Module.finrank_self K
      change Module.finrank K (LinearMap.range Bv_lin) + Module.finrank K W = Module.finrank K V at hrk
      omega
    have hW_nd : ∀ w ∈ W, (∀ y ∈ W, B w y = 0) → w = 0 := by
      intro w hw hzero
      by_contra hw0
      obtain ⟨y, hy⟩ : ∃ y : V, B w y ≠ 0 := by
        by_contra h
        push Not at h
        exact hw0 (hB.2.2.2 w h)
      have hy_decomp : y - (B v y / B v v) • v ∈ W := by
        change Bv_lin (y - (B v y / B v v) • v) = 0
        rw [map_sub, map_smul, smul_eq_mul]
        change B v y - (B v y / B v v) * B v v = 0
        rw [div_mul_cancel₀ _ hv0, sub_self]
      have hwy : B w (y - (B v y / B v v) • v) = 0 := hzero _ hy_decomp
      have hwv : B w v = 0 := by
        rw [hB.2.2.1 w v, show B v w = 0 from hw, map_zero]
      rw [hermitian_sub_right hB, hB.2.1, hwv, mul_zero, sub_zero] at hwy
      exact hy hwy
    let BW : W → W → K := fun x y => B x.1 y.1
    have hBW : IsHermitianForm σ BW :=
      { 1 := fun x y z => hB.1 x.1 y.1 z.1
        2 :=
          { 1 := fun c x y => hB.2.1 c x.1 y.1
            2 :=
              { 1 := fun x y => hB.2.2.1 x.1 y.1
                2 := fun x hx => Subtype.ext (hW_nd x.1 x.2 fun y hy => hx ⟨y, hy⟩) } } }
    obtain ⟨e₁W, e₂W, _, he₁₁, he₂₂, he₁₂⟩ :=
      exists_hyperbolic_pair_hermitian hσ_inv hσ_ne hBW hW_fin
    let u₁ : V := e₁W.1
    let u₂ : V := e₂W.1
    have hvu₁ : B v u₁ = 0 := e₁W.2
    have hvu₂ : B v u₂ = 0 := e₂W.2
    have hu₁v : B u₁ v = 0 := by rw [hB.2.2.1, hvu₁, map_zero]
    have hu₂v : B u₂ v = 0 := by rw [hB.2.2.1, hvu₂, map_zero]
    have hu₁₁ : B u₁ u₁ = 0 := he₁₁
    have hu₂₂ : B u₂ u₂ = 0 := he₂₂
    have hu₁₂ : B u₁ u₂ = 1 := he₁₂
    have hu₂₁ : B u₂ u₁ = 1 := by rw [hB.2.2.1, hu₁₂, map_one]
    have hlin3 : LinearIndependent K ![v, u₁, u₂] := by
      rw [Fintype.linearIndependent_iff]
      intro f hf
      rw [Fin.sum_univ_three] at hf
      have hf0 : f 0 = 0 := by
        have hB1 := congrArg (fun z => B v z) hf
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hB1
        rw [hB.1, hB.1, hB.2.1, hB.2.1, hB.2.1, hvu₁, hvu₂, hermitian_zero_right hB,
          mul_zero, mul_zero, add_zero, add_zero] at hB1
        exact (mul_eq_zero.1 hB1).resolve_right hv0
      have hf2 : f 2 = 0 := by
        have hB1 := congrArg (fun z => B u₁ z) hf
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hB1
        rw [hB.1, hB.1, hB.2.1, hB.2.1, hB.2.1, hu₁v, hu₁₁, hu₁₂, hermitian_zero_right hB,
          mul_zero, mul_zero, zero_add, zero_add, mul_one] at hB1
        exact hB1
      have hf1 : f 1 = 0 := by
        have hB1 := congrArg (fun z => B u₂ z) hf
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hB1
        rw [hB.1, hB.1, hB.2.1, hB.2.1, hB.2.1, hu₂v, hu₂₁, hu₂₂, hermitian_zero_right hB,
          mul_zero, mul_zero, zero_add, add_zero, mul_one] at hB1
        exact hB1
      intro i; fin_cases i <;> assumption
    obtain ⟨a₁, α₂, hgv1⟩ := centralizer_SUV_anisotropic_fix hσ_inv hσ_ne hB hg h_iso_fix lam hlam0
      hlam_tr hlin3 hvu₁ hvu₂ hu₁₁ hu₂₂ hu₁₂
    have hlin3' : LinearIndependent K ![v, u₂, u₁] := by
      have hcomp := hlin3.comp (![0, 2, 1] : Fin 3 → Fin 3) (fun a b hab => by
        fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide))
      rwa [show ![v, u₁, u₂] ∘ ![0, 2, 1] = ![v, u₂, u₁] from
        funext fun i => by fin_cases i <;> rfl] at hcomp
    obtain ⟨a₂', α₁, hgv2⟩ := centralizer_SUV_anisotropic_fix hσ_inv hσ_ne hB hg h_iso_fix lam hlam0
      hlam_tr hlin3' hvu₂ hvu₁ hu₂₂ hu₁₁ hu₂₁
    have hzero_lin : (a₁ - a₂') • v + (-α₁) • u₁ + α₂ • u₂ = 0 := by
      have : (a₁ • v + α₂ • u₂) - (a₂' • v + α₁ • u₁) = 0 := by rw [← hgv1, ← hgv2, sub_self]
      calc (a₁ - a₂') • v + (-α₁) • u₁ + α₂ • u₂
          = (a₁ • v + α₂ • u₂) - (a₂' • v + α₁ • u₁) := by module
        _ = 0 := this
    have hcomb3 := Fintype.linearIndependent_iff.1 hlin3
      (fun i => if i = 0 then a₁ - a₂' else if i = 1 then -α₁ else α₂)
      (by rw [Fin.sum_univ_three]; simpa using hzero_lin)
    have hα₂0 : α₂ = 0 := by simpa using hcomb3 2
    rw [hα₂0, zero_smul, add_zero] at hgv1
    exact ⟨a₁, hgv1⟩

private def siegelTransv {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (u w : V) (hu : Q u = 0) (hw : Q w = 0)
    (huw : QuadraticMap.polarBilin Q u w = 0) : Perm V where
  toFun x := x + (QuadraticMap.polarBilin Q w x) • u - (QuadraticMap.polarBilin Q u x) • w
  invFun x := x - (QuadraticMap.polarBilin Q w x) • u + (QuadraticMap.polarBilin Q u x) • w
  left_inv x := by
    dsimp only
    have hwu : QuadraticMap.polarBilin Q w u = 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact huw
    have huu : QuadraticMap.polarBilin Q u u = 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hu, smul_zero]
    have hww : QuadraticMap.polarBilin Q w w = 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hw, smul_zero]
    have hBw : QuadraticMap.polarBilin Q w
        (x + QuadraticMap.polarBilin Q w x • u - QuadraticMap.polarBilin Q u x • w) =
        QuadraticMap.polarBilin Q w x := by
      simp [map_sub, map_add, map_smul, hwu, hww]
    have hBu : QuadraticMap.polarBilin Q u
        (x + QuadraticMap.polarBilin Q w x • u - QuadraticMap.polarBilin Q u x • w) =
        QuadraticMap.polarBilin Q u x := by
      simp [map_sub, map_add, map_smul, huu, huw]
    rw [hBw, hBu]; module
  right_inv x := by
    dsimp only
    have hwu : QuadraticMap.polarBilin Q w u = 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact huw
    have huu : QuadraticMap.polarBilin Q u u = 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hu, smul_zero]
    have hww : QuadraticMap.polarBilin Q w w = 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hw, smul_zero]
    have hBw : QuadraticMap.polarBilin Q w
        (x - QuadraticMap.polarBilin Q w x • u + QuadraticMap.polarBilin Q u x • w) =
        QuadraticMap.polarBilin Q w x := by
      simp [map_sub, map_add, map_smul, hwu, hww]
    have hBu : QuadraticMap.polarBilin Q u
        (x - QuadraticMap.polarBilin Q w x • u + QuadraticMap.polarBilin Q u x • w) =
        QuadraticMap.polarBilin Q u x := by
      simp [map_sub, map_add, map_smul, huu, huw]
    rw [hBw, hBu]; module

private lemma siegelTransv_mem_SOV {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (Q : QuadraticForm K V) (u w : V) (hu : Q u = 0) (hw : Q w = 0)
    (huw : QuadraticMap.polarBilin Q u w = 0) :
    siegelTransv Q u w hu hw huw ∈ SOV K V Q := by
  have hwu : QuadraticMap.polarBilin Q w u = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact huw
  have huu : QuadraticMap.polarBilin Q u u = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hu, smul_zero]
  have hww : QuadraticMap.polarBilin Q w w = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hw, smul_zero]
  let φw : V →ₗ[K] K := QuadraticMap.polarBilin Q w
  let φu : V →ₗ[K] K := -(QuadraticMap.polarBilin Q u)
  have hφwu : φw u = 0 := hwu
  have hφuw : φu w = 0 := by simp [φu, huw]
  let T₁ := unipotentTransvEquiv u φw hφwu
  let T₂ := unipotentTransvEquiv w φu hφuw
  let L : V ≃ₗ[K] V := T₁.trans T₂
  have hL_eq : L.toEquiv = siegelTransv Q u w hu hw huw := by
    ext x
    change (x + φw x • u) + φu (x + φw x • u) • w =
      x + (QuadraticMap.polarBilin Q w x) • u - (QuadraticMap.polarBilin Q u x) • w
    have hφux : φu (x + φw x • u) = -(QuadraticMap.polarBilin Q u x) := by
      change -((QuadraticMap.polarBilin Q) u (x + φw x • u)) = -((QuadraticMap.polarBilin Q) u x)
      rw [map_add, map_smul, smul_eq_mul, huu, mul_zero, add_zero]
    rw [hφux]; simp only [φw]; module
  have hL_SLV : siegelTransv Q u w hu hw huw ∈ SLV K V := by
    rw [← hL_eq]
    have h1 : T₁.toEquiv ∈ SLV K V := unipotentTransvEquiv_mem_SLV u φw hφwu
    have h2 : T₂.toEquiv ∈ SLV K V := unipotentTransvEquiv_mem_SLV w φu hφuw
    exact (SLV K V).mul_mem h2 h1
  have hL_GOV : siegelTransv Q u w hu hw huw ∈ GOV K V Q := by
    refine ⟨L, hL_eq.symm, fun x => ?_⟩
    have hL_eval : L x = (x + (QuadraticMap.polarBilin Q w x) • u) +
        (-QuadraticMap.polarBilin Q u x) • w := by
      change (L.toEquiv x) = _
      rw [hL_eq]
      change x + (QuadraticMap.polarBilin Q w x) • u - (QuadraticMap.polarBilin Q u x) • w = _
      module
    rw [hL_eval]
    have hQ1 : Q (x + QuadraticMap.polarBilin Q w x • u) =
        Q x + QuadraticMap.polarBilin Q w x * QuadraticMap.polarBilin Q x u := by
      rw [QuadraticMap.map_add Q x (QuadraticMap.polarBilin Q w x • u),
        QuadraticMap.map_smul Q _ u, hu, smul_zero, add_zero,
        ← QuadraticMap.polarBilin_apply_apply, LinearMap.map_smul, smul_eq_mul]
    have hQ2 : Q ((x + QuadraticMap.polarBilin Q w x • u) + (-QuadraticMap.polarBilin Q u x) • w) =
        Q (x + QuadraticMap.polarBilin Q w x • u) +
          (-QuadraticMap.polarBilin Q u x) * QuadraticMap.polarBilin Q x w := by
      rw [QuadraticMap.map_add Q (x + QuadraticMap.polarBilin Q w x • u)
          ((-QuadraticMap.polarBilin Q u x) • w),
        QuadraticMap.map_smul Q _ w, hw, smul_zero, add_zero,
        ← QuadraticMap.polarBilin_apply_apply]
      have hpol : QuadraticMap.polarBilin Q (x + QuadraticMap.polarBilin Q w x • u)
          ((-QuadraticMap.polarBilin Q u x) • w) =
          (-QuadraticMap.polarBilin Q u x) * QuadraticMap.polarBilin Q x w := by
        rw [LinearMap.map_smul, LinearMap.map_add, LinearMap.add_apply, LinearMap.map_smul,
          LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, huw, mul_zero, add_zero]
      rw [hpol]
    rw [hQ2, hQ1]
    have hcomm_xw : QuadraticMap.polarBilin Q x w = QuadraticMap.polarBilin Q w x := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
      rfl
    have hcomm_xu : QuadraticMap.polarBilin Q x u = QuadraticMap.polarBilin Q u x := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
      rfl
    rw [hcomm_xw, hcomm_xu]
    ring
  exact ⟨hL_GOV, hL_SLV⟩

private lemma siegelTransv_commutator_mem_OmegaV {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] (Q : QuadraticForm K V) (u w e f : V)
    (hu : Q u = 0) (hw : Q w = 0) (he : Q e = 0) (hf : Q f = 0)
    (huw : QuadraticMap.polarBilin Q u w = 0)
    (hue : QuadraticMap.polarBilin Q u e = 0) (huf : QuadraticMap.polarBilin Q u f = 0)
    (hwe : QuadraticMap.polarBilin Q w e = 0) (hwf : QuadraticMap.polarBilin Q w f = 0)
    (hef : QuadraticMap.polarBilin Q e f = 1) :
    siegelTransv Q u w hu hw huw ∈ OmegaV K V Q := by
  let B := QuadraticMap.polarBilin Q
  have heu : B e u = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hue
  have hfu : B f u = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact huf
  have hew : B e w = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hwe
  have hfw : B f w = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hwf
  have hfe : B f e = 1 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hef
  have huu : B u u = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hu, smul_zero]
  have hww : B w w = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hw, smul_zero]
  have hee : B e e = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, he, smul_zero]
  have hff : B f f = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hf, smul_zero]
  have hwu : B w u = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact huw
  let A := siegelTransv Q u e hu he hue
  let C := siegelTransv Q f w hf hw hfw
  let S := siegelTransv Q u w hu hw huw
  have hA_mem : A ∈ SOV K V Q := siegelTransv_mem_SOV Q u e hu he hue
  have hC_mem : C ∈ SOV K V Q := siegelTransv_mem_SOV Q f w hf hw hfw
  have hcomm_mem : A * C * A⁻¹ * C⁻¹ ∈ OmegaV K V Q := by
    rw [OmegaV, ← commutatorElement_def]
    exact Subgroup.commutator_mem_commutator hA_mem hC_mem
  have heq : A * C * A⁻¹ * C⁻¹ = S := by
    rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
    ext x
    simp only [Perm.mul_apply, A, C, S, siegelTransv, Equiv.coe_fn_mk]
    have hwe' : QuadraticMap.polarBilin Q w e = 0 := hwe
    have hwu' : QuadraticMap.polarBilin Q w u = 0 := hwu
    have hww' : QuadraticMap.polarBilin Q w w = 0 := hww
    have hue' : QuadraticMap.polarBilin Q u e = 0 := hue
    have huf' : QuadraticMap.polarBilin Q u f = 0 := huf
    have huw' : QuadraticMap.polarBilin Q u w = 0 := huw
    have huu' : QuadraticMap.polarBilin Q u u = 0 := huu
    have hwf' : QuadraticMap.polarBilin Q w f = 0 := hwf
    have hfe' : QuadraticMap.polarBilin Q f e = 1 := hfe
    have hff' : QuadraticMap.polarBilin Q f f = 0 := hff
    have hfu' : QuadraticMap.polarBilin Q f u = 0 := hfu
    have hfw' : QuadraticMap.polarBilin Q f w = 0 := hfw
    have hee' : QuadraticMap.polarBilin Q e e = 0 := hee
    have hef' : QuadraticMap.polarBilin Q e f = 1 := hef
    have heu' : QuadraticMap.polarBilin Q e u = 0 := heu
    have hew' : QuadraticMap.polarBilin Q e w = 0 := hew
    simp only [map_sub, map_add, map_smul, smul_eq_mul,
      hue', huf', hwe', hwf', huw', huu', hww', hee', hff', hef', hfe', hwu', hfu', hfw', heu', hew']
    module
  change S ∈ OmegaV K V Q
  rw [← heq]
  exact hcomm_mem

private lemma nondeg_perp_hyperbolic {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (e f : V) (he : Q e = 0) (hf : Q f = 0) (hef : QuadraticMap.polarBilin Q e f = 1) :
    let W := LinearMap.ker (QuadraticMap.polarBilin Q e) ⊓
      LinearMap.ker (QuadraticMap.polarBilin Q f)
    (QuadraticMap.polarBilin (Q.comp W.subtype)).Nondegenerate := by
  intro W
  let B := QuadraticMap.polarBilin Q
  have hfe : B f e = 1 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hef
  have hee : B e e = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, he, smul_zero]
  have hff : B f f = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hf, smul_zero]
  have hpol : ∀ x y : W, QuadraticMap.polarBilin (Q.comp W.subtype) x y = B x.1 y.1 :=
    fun _ _ => rfl
  have hsep : ∀ w : W, (∀ y : W, B w.1 y.1 = 0) → w = 0 := by
    intro w hw0
    have hV : ∀ z : V, B w.1 z = 0 := by
      intro z
      let zW : V := z - B e z • f - B f z • e
      have hzW_mem : zW ∈ W := by
        refine ⟨?_, ?_⟩
        · change B e (z - B e z • f - B f z • e) = 0
          simp [B, zW, map_sub, map_smul, hef, hee]
        · change B f (z - B e z • f - B f z • e) = 0
          simp [B, zW, map_sub, map_smul, hfe, hff]
      have hwzW : B w.1 zW = 0 := hw0 ⟨zW, hzW_mem⟩
      have hwe : B w.1 e = 0 := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact w.2.1
      have hwf : B w.1 f = 0 := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact w.2.2
      simp only [zW, map_sub, map_smul, smul_eq_mul, hwf, hwe, mul_zero, sub_zero] at hwzW
      exact hwzW
    exact Subtype.ext (hQ.1 w.1 hV)
  refine ⟨fun w hw => hsep w fun y => hw y, fun w hw => hsep w fun y => ?_⟩
  have h1 : B y.1 w.1 = 0 := hw y
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm] at h1
  exact h1

/-- Any `g ∈ ΓL(V)` (`dim V ≥ 7`) commuting with `Ω(V, Q)` is a scalar `c • id`. -/
theorem centralizer_OmegaV_le_scalars {K V : Type*} [Field K] [Fintype K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] (hd : 7 ≤ Module.finrank K V)
    {Q : QuadraticForm K V} (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    {g : Perm V} (hg : g ∈ GammaL K V) (hcomm : ∀ x ∈ OmegaV K V Q, g * x = x * g) :
    g ∈ (scalarHom K V).range.map (GammaL K V).subtype := by
  let B := QuadraticMap.polarBilin Q
  have hfin_ker2 : ∀ (W₀ : Submodule K V) (a b : V),
      Module.finrank K W₀ ≤
        Module.finrank K ↥(W₀ ⊓ (LinearMap.ker (B a) ⊓ LinearMap.ker (B b))) + 2 := by
    intro W₀ a b
    let φ : W₀ →ₗ[K] (K × K) :=
      { toFun := fun x => (B a x.1, B b x.1)
        map_add' := fun x y => by simp
        map_smul' := fun r x => by simp }
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    have hr_le : Module.finrank K (LinearMap.range φ) ≤ 2 := by
      calc Module.finrank K (LinearMap.range φ) ≤ Module.finrank K (K × K) := Submodule.finrank_le _
        _ = 2 := by simp [Module.finrank_prod]
    have hmap_le : Submodule.map W₀.subtype (LinearMap.ker φ) ≤
        W₀ ⊓ (LinearMap.ker (B a) ⊓ LinearMap.ker (B b)) := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x.2, (Prod.ext_iff.1 hx).1, (Prod.ext_iff.1 hx).2⟩
    have hker_le : Module.finrank K (LinearMap.ker φ) ≤
        Module.finrank K ↥(W₀ ⊓ (LinearMap.ker (B a) ⊓ LinearMap.ker (B b))) := by
      calc Module.finrank K (LinearMap.ker φ)
          = Module.finrank K (Submodule.map W₀.subtype (LinearMap.ker φ)) :=
            (Submodule.finrank_map_subtype_eq W₀ (LinearMap.ker φ)).symm
        _ ≤ Module.finrank K ↥(W₀ ⊓ (LinearMap.ker (B a) ⊓ LinearMap.ker (B b))) :=
            Submodule.finrank_mono hmap_le
    omega
  have h_sing_fix : ∀ u : V, Q u = 0 → ∃ c : K, g u = c • u := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0; exact ⟨1, by rw [smul_zero, GammaL_map_zero K V hg]⟩
    · obtain ⟨y, hy⟩ : ∃ y : V, B u y ≠ 0 := by
        by_contra h
        push Not at h
        exact hu0 (hQnd.1 u h)
      let y₁ : V := (B u y)⁻¹ • y
      have huy₁ : B u y₁ = 1 := by simp [y₁, inv_mul_cancel₀ hy]
      have hy₁u : B y₁ u = 1 := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact huy₁
      let u' : V := y₁ + (-(Q y₁)) • u
      have huu : B u u = 0 := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hu, smul_zero]
      have hu' : Q u' = 0 := by
        dsimp only [u']
        have hy₁u' : QuadraticMap.polarBilin Q y₁ u = 1 := hy₁u
        rw [QuadraticMap.map_add Q, QuadraticMap.map_smul Q (-Q y₁) u, hu, smul_zero, add_zero,
          ← QuadraticMap.polarBilin_apply_apply, LinearMap.map_smul, smul_eq_mul, hy₁u', mul_one,
          add_neg_cancel]
      have huu' : B u u' = 1 := by simp [u', huu, huy₁]
      let W₁ : Submodule K V := LinearMap.ker (B u) ⊓ LinearMap.ker (B u')
      have hW1_nd : (QuadraticMap.polarBilin (Q.comp W₁.subtype)).Nondegenerate :=
        nondeg_perp_hyperbolic Q hQnd u u' hu hu' huu'
      have hW1_fin : 5 ≤ Module.finrank K W₁ := by
        have h := hfin_ker2 ⊤ u u'
        rw [top_inf_eq, finrank_top (R := K) (M := V)] at h
        dsimp only [W₁]
        omega
      obtain ⟨e₂W, f₂W, _, he₂, hf₂, he₂f₂⟩ :=
        exists_hyperbolic_pair_quadratic (Q.comp W₁.subtype) hW1_nd (by omega)
      let e₂ : V := e₂W.1
      let f₂ : V := f₂W.1
      have he₂_Q : Q e₂ = 0 := he₂
      have hf₂_Q : Q f₂ = 0 := hf₂
      have he₂_W : e₂ ∈ W₁ := e₂W.2
      have hf₂_W : f₂ ∈ W₁ := f₂W.2
      have hue₂ : B u e₂ = 0 := he₂_W.1
      have hu'e₂ : B u' e₂ = 0 := he₂_W.2
      have huf₂ : B u f₂ = 0 := hf₂_W.1
      have hu'f₂ : B u' f₂ = 0 := hf₂_W.2
      have he₂f₂' : B e₂ f₂ = 1 := he₂f₂
      have hf₂e₂ : B f₂ e₂ = 1 := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact he₂f₂'
      have he₂₂ : B e₂ e₂ = 0 := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, he₂_Q, smul_zero]
      have hf₂₂ : B f₂ f₂ = 0 := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hf₂_Q, smul_zero]
      let W₂ : Submodule K V := W₁ ⊓ (LinearMap.ker (B e₂) ⊓ LinearMap.ker (B f₂))
      have hW2_fin : 3 ≤ Module.finrank K W₂ := by
        have h := hfin_ker2 W₁ e₂ f₂
        change Module.finrank K W₁ ≤ Module.finrank K W₂ + 2 at h
        omega
      have h3_exists : ∃ e₃W f₃W : W₂, e₃W ≠ 0 ∧ Q e₃W.1 = 0 ∧ Q f₃W.1 = 0 ∧ B e₃W.1 f₃W.1 = 1 := by
        let W₁₂ := LinearMap.ker (QuadraticMap.polarBilin (Q.comp W₁.subtype) e₂W) ⊓
          LinearMap.ker (QuadraticMap.polarBilin (Q.comp W₁.subtype) f₂W)
        have hW12_nd : (QuadraticMap.polarBilin ((Q.comp W₁.subtype).comp W₁₂.subtype)).Nondegenerate :=
          nondeg_perp_hyperbolic (Q.comp W₁.subtype) hW1_nd e₂W f₂W he₂ hf₂ he₂f₂
        have hW12_fin : 3 ≤ Module.finrank K W₁₂ := by
          let φ₁ : W₁ →ₗ[K] (K × K) :=
            { toFun := fun z => (B e₂ z.1, B f₂ z.1)
              map_add' := fun a b => by simp
              map_smul' := fun r a => by simp }
          have hrk := LinearMap.finrank_range_add_finrank_ker φ₁
          have hr_le : Module.finrank K (LinearMap.range φ₁) ≤ 2 := by
            calc Module.finrank K (LinearMap.range φ₁) ≤ Module.finrank K (K × K) := Submodule.finrank_le _
              _ = 2 := by simp [Module.finrank_prod]
          have hker_eq : LinearMap.ker φ₁ = W₁₂ := by
            ext z; exact Prod.ext_iff
          rw [hker_eq] at hrk
          omega
        obtain ⟨a, b, ha0, haQ, hbQ, hab⟩ :=
          exists_hyperbolic_pair_quadratic ((Q.comp W₁.subtype).comp W₁₂.subtype) hW12_nd hW12_fin
        exact ⟨⟨a.1.1, a.1.2, a.2.1, a.2.2⟩, ⟨b.1.1, b.1.2, b.2.1, b.2.2⟩,
          fun h => ha0 (Subtype.ext (Subtype.ext (congrArg (fun z : W₂ => (z : V)) h))),
          haQ, hbQ, hab⟩
      obtain ⟨e₃W, f₃W, _, he₃, hf₃, he₃f₃⟩ := h3_exists
      let e₃ : V := e₃W.1
      let f₃ : V := f₃W.1
      have hSe2 : siegelTransv Q u e₂ hu he₂ hue₂ ∈ OmegaV K V Q :=
        siegelTransv_commutator_mem_OmegaV Q u e₂ e₃ f₃ hu he₂ he₃ hf₃ hue₂
          e₃W.2.1.1 f₃W.2.1.1 e₃W.2.2.1 f₃W.2.2.1 he₃f₃
      have hSf2 : siegelTransv Q u f₂ hu hf₂ huf₂ ∈ OmegaV K V Q :=
        siegelTransv_commutator_mem_OmegaV Q u f₂ e₃ f₃ hu hf₂ he₃ hf₃ huf₂
          e₃W.2.1.1 f₃W.2.1.1 e₃W.2.2.2 f₃W.2.2.2 he₃f₃
      obtain ⟨τ, ha, _⟩ := hg
      have heq_e : g u = B e₂ (g f₂) • u - B u (g f₂) • e₂ := by
        have hgf := congrArg (fun p : Perm V => p f₂) (hcomm _ hSe2)
        have h1 : (g * siegelTransv Q u e₂ hu he₂ hue₂) f₂ = g f₂ + g u := by
          rw [Perm.mul_apply]
          change g (f₂ + B e₂ f₂ • u - B u f₂ • e₂) = g f₂ + g u
          rw [he₂f₂', huf₂, one_smul, zero_smul, sub_zero, ha]
        have h2 : (siegelTransv Q u e₂ hu he₂ hue₂ * g) f₂ =
            g f₂ + B e₂ (g f₂) • u - B u (g f₂) • e₂ := by
          rw [Perm.mul_apply]; rfl
        rw [h1, h2] at hgf
        calc g u = (g f₂ + g u) - g f₂ := by abel
          _ = (g f₂ + B e₂ (g f₂) • u - B u (g f₂) • e₂) - g f₂ := by rw [hgf]
          _ = B e₂ (g f₂) • u - B u (g f₂) • e₂ := by abel
      have heq_f : g u = B f₂ (g e₂) • u - B u (g e₂) • f₂ := by
        have hge := congrArg (fun p : Perm V => p e₂) (hcomm _ hSf2)
        have h1 : (g * siegelTransv Q u f₂ hu hf₂ huf₂) e₂ = g e₂ + g u := by
          rw [Perm.mul_apply]
          change g (e₂ + B f₂ e₂ • u - B u e₂ • f₂) = g e₂ + g u
          rw [hf₂e₂, hue₂, one_smul, zero_smul, sub_zero, ha]
        have h2 : (siegelTransv Q u f₂ hu hf₂ huf₂ * g) e₂ =
            g e₂ + B f₂ (g e₂) • u - B u (g e₂) • f₂ := by
          rw [Perm.mul_apply]; rfl
        rw [h1, h2] at hge
        calc g u = (g e₂ + g u) - g e₂ := by abel
          _ = (g e₂ + B f₂ (g e₂) • u - B u (g e₂) • f₂) - g e₂ := by rw [hge]
          _ = B f₂ (g e₂) • u - B u (g e₂) • f₂ := by abel
      have hlin3 : LinearIndependent K ![u, e₂, f₂] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        rw [Fin.sum_univ_three] at hc
        have hu'u : B u' u = 1 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact huu'
        have hc0 : c 0 = 0 := by
          have := congrArg (B u') hc
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            map_add, map_smul, smul_eq_mul, hu'u, hu'e₂, hu'f₂, map_zero,
            mul_one, mul_zero, add_zero] at this
          exact this
        have hc2 : c 2 = 0 := by
          have := congrArg (B e₂) hc
          have he₂u : B e₂ u = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hue₂
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            map_add, map_smul, smul_eq_mul, he₂u, he₂₂, he₂f₂', map_zero,
            mul_zero, mul_one, zero_add] at this
          exact this
        have hc1 : c 1 = 0 := by
          have := congrArg (B f₂) hc
          have hf₂u : B f₂ u = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact huf₂
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            map_add, map_smul, smul_eq_mul, hf₂u, hf₂e₂, hf₂₂, map_zero,
            mul_zero, mul_one, zero_add, add_zero] at this
          exact this
        intro i; fin_cases i <;> assumption
      have hsub : (B e₂ (g f₂) - B f₂ (g e₂)) • u + (-B u (g f₂)) • e₂ + B u (g e₂) • f₂ = 0 := by
        have : (B e₂ (g f₂) • u - B u (g f₂) • e₂) - (B f₂ (g e₂) • u - B u (g e₂) • f₂) = 0 := by
          rw [← heq_e, ← heq_f, sub_self]
        calc (B e₂ (g f₂) - B f₂ (g e₂)) • u + (-B u (g f₂)) • e₂ + B u (g e₂) • f₂
            = (B e₂ (g f₂) • u - B u (g f₂) • e₂) - (B f₂ (g e₂) • u - B u (g e₂) • f₂) := by module
          _ = 0 := this
      have hcomb := linearIndependent_iff'.1 hlin3 Finset.univ
        (fun i => if i = 0 then B e₂ (g f₂) - B f₂ (g e₂)
          else if i = 1 then -B u (g f₂) else B u (g e₂))
        (by rw [Fin.sum_univ_three]; simpa using hsub)
      have hcoef : B u (g f₂) = 0 := neg_eq_zero.1 (by simpa using hcomb 1 (Finset.mem_univ 1))
      rw [hcoef, zero_smul, sub_zero] at heq_e
      exact ⟨B e₂ (g f₂), heq_e⟩
  refine gammaL_scalar_of_fixes_lines (by omega) hg fun v => ?_
  by_cases hv : Q v = 0
  · exact h_sing_fix v hv
  · have hv0 : v ≠ 0 := fun h => hv (by subst h; simp)
    let Wv : Submodule K V := LinearMap.ker (B v)
    have hWv_fin : 6 ≤ Module.finrank K Wv := by
      have hrk := LinearMap.finrank_range_add_finrank_ker (B v)
      have hr_le : Module.finrank K (LinearMap.range (B v)) ≤ 1 := by
        calc Module.finrank K (LinearMap.range (B v)) ≤ Module.finrank K K := Submodule.finrank_le _
          _ = 1 := Module.finrank_self K
      change Module.finrank K (LinearMap.range (B v)) + Module.finrank K Wv = Module.finrank K V at hrk
      omega
    have hhyp_in_perp : ∀ W₀ : Submodule K V, W₀ ≤ Wv → 3 ≤ Module.finrank K W₀ →
        (∀ x ∈ W₀, (∀ y ∈ W₀, B x y = 0) → ∃ a : K, x = a • v) →
        ∃ e f : V, e ∈ W₀ ∧ f ∈ W₀ ∧ Q e = 0 ∧ Q f = 0 ∧ B e f = 1 := by
      intro W₀ _ hdim hrad
      obtain ⟨eW, heW0, heWQ⟩ := exists_ne_zero_quadratic_eq_zero (Q.comp W₀.subtype) hdim
      let e : V := eW.1
      have he0 : e ≠ 0 := fun h => heW0 (Subtype.ext h)
      have he_Q : Q e = 0 := heWQ
      have he_not_rad : ∃ y ∈ W₀, B e y ≠ 0 := by
        by_contra h
        push Not at h
        obtain ⟨a, ha⟩ := hrad e eW.2 h
        have haQ : Q e = a ^ 2 * Q v := by
          rw [ha, QuadraticMap.map_smul, smul_eq_mul, sq]
        rw [he_Q] at haQ
        have ha0 : a = 0 := by
          rcases mul_eq_zero.1 haQ.symm with ha2 | hv0'
          · exact eq_zero_of_mul_self_eq_zero (by rwa [← sq])
          · exact absurd hv0' hv
        exact he0 (by rw [ha, ha0, zero_smul])
      obtain ⟨y, hyW, hey⟩ := he_not_rad
      let y₁ := (B e y)⁻¹ • y
      have hy₁W : y₁ ∈ W₀ := W₀.smul_mem _ hyW
      have hey₁ : B e y₁ = 1 := by simp [y₁, inv_mul_cancel₀ hey]
      have hy₁e : B y₁ e = 1 := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hey₁
      let f := y₁ + (-(Q y₁)) • e
      have hfW : f ∈ W₀ := W₀.add_mem hy₁W (W₀.smul_mem _ eW.2)
      have hee : B e e = 0 := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, he_Q, smul_zero]
      have hf_Q : Q f = 0 := by
        dsimp only [f]
        have hy₁e' : QuadraticMap.polarBilin Q y₁ e = 1 := hy₁e
        rw [QuadraticMap.map_add Q, QuadraticMap.map_smul Q (-Q y₁) e, he_Q, smul_zero, add_zero,
          ← QuadraticMap.polarBilin_apply_apply, LinearMap.map_smul, smul_eq_mul, hy₁e', mul_one,
          add_neg_cancel]
      exact ⟨e, f, eW.2, hfW, he_Q, hf_Q, by simp [f, hee, hey₁]⟩
    obtain ⟨z, hz⟩ : ∃ z : V, B v z ≠ 0 := by
      by_contra h
      push Not at h
      exact hv0 (hQnd.1 v h)
    let z₁ : V := (B v z)⁻¹ • z
    have hvz₁ : B v z₁ = 1 := by simp [z₁, inv_mul_cancel₀ hz]
    have hWv_rad : ∀ x ∈ Wv, (∀ y ∈ Wv, B x y = 0) → ∃ a : K, x = a • v := by
      intro x _ hzero
      refine ⟨B x z₁, sub_eq_zero.1 (hQnd.1 (x - B x z₁ • v) fun w => ?_)⟩
      have hw : w - B v w • z₁ ∈ Wv := by
        change B v (w - B v w • z₁) = 0
        rw [map_sub, map_smul, smul_eq_mul, hvz₁, mul_one, sub_self]
      have h1 : B x (w - B v w • z₁) = 0 := hzero _ hw
      rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h1
      rw [map_sub, LinearMap.sub_apply, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul,
        h1, mul_comm, sub_self]
    obtain ⟨e₁, f₁, he₁W, hf₁W, he₁Q, hf₁Q, he₁f₁⟩ :=
      hhyp_in_perp Wv le_rfl (by omega) hWv_rad
    have hve₁ : B v e₁ = 0 := he₁W
    have hvf₁ : B v f₁ = 0 := hf₁W
    have hf₁e₁ : B f₁ e₁ = 1 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact he₁f₁
    have he₁₁ : B e₁ e₁ = 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, he₁Q, smul_zero]
    have hf₁₁ : B f₁ f₁ = 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hf₁Q, smul_zero]
    let W₂ : Submodule K V := Wv ⊓ (LinearMap.ker (B e₁) ⊓ LinearMap.ker (B f₁))
    have hW2_fin : 4 ≤ Module.finrank K W₂ := by
      have h := hfin_ker2 Wv e₁ f₁
      change Module.finrank K Wv ≤ Module.finrank K W₂ + 2 at h
      omega
    have hW2_rad : ∀ x ∈ W₂, (∀ y ∈ W₂, B x y = 0) → ∃ a : K, x = a • v := by
      intro x hx hzero
      let z₂ : V := z₁ - B e₁ z₁ • f₁ - B f₁ z₁ • e₁
      have hvz₂ : B v z₂ = 1 := by
        simp only [z₂, map_sub, map_smul, smul_eq_mul, hvz₁, hve₁, hvf₁, mul_zero, sub_zero]
      have he₁z₂ : B e₁ z₂ = 0 := by
        dsimp only [z₂]
        simp only [map_sub, map_smul, smul_eq_mul, he₁f₁, he₁₁, mul_one, mul_zero, sub_zero,
          sub_self]
      have hf₁z₂ : B f₁ z₂ = 0 := by
        dsimp only [z₂]
        simp only [map_sub, map_smul, smul_eq_mul, hf₁e₁, hf₁₁, mul_one, mul_zero, sub_zero,
          sub_self]
      refine ⟨B x z₂, sub_eq_zero.1 (hQnd.1 (x - B x z₂ • v) fun w => ?_)⟩
      let w₁ := w - B e₁ w • f₁ - B f₁ w • e₁
      have hw₁e₁ : B e₁ w₁ = 0 := by
        dsimp only [w₁]
        simp only [map_sub, map_smul, smul_eq_mul, he₁f₁, he₁₁, mul_one, mul_zero, sub_zero,
          sub_self]
      have hw₁f₁ : B f₁ w₁ = 0 := by
        dsimp only [w₁]
        simp only [map_sub, map_smul, smul_eq_mul, hf₁e₁, hf₁₁, mul_one, mul_zero, sub_zero,
          sub_self]
      let w₂ := w₁ - B v w₁ • z₂
      have hw₂_mem : w₂ ∈ W₂ := by
        refine ⟨?_, ?_, ?_⟩
        · change B v w₂ = 0
          dsimp only [w₂]
          rw [map_sub, map_smul, smul_eq_mul, hvz₂, mul_one, sub_self]
        · change B e₁ w₂ = 0
          dsimp only [w₂]
          rw [map_sub, map_smul, smul_eq_mul, hw₁e₁, he₁z₂, mul_zero, sub_self]
        · change B f₁ w₂ = 0
          dsimp only [w₂]
          rw [map_sub, map_smul, smul_eq_mul, hw₁f₁, hf₁z₂, mul_zero, sub_self]
      have hxw2 : B x w₂ = 0 := hzero _ hw₂_mem
      have hxe₁ : B x e₁ = 0 := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hx.2.1
      have hxf₁ : B x f₁ = 0 := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hx.2.2
      have hxw1 : B x w₁ = B x w := by
        simp [w₁, hxe₁, hxf₁]
      have hxw : B x w = B x z₂ * B v w₁ := by
        rw [← hxw1]
        have := hxw2
        dsimp only [w₂] at this
        rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
        rw [this, mul_comm]
      have hvw1 : B v w₁ = B v w := by
        simp [w₁, hve₁, hvf₁]
      rw [map_sub, LinearMap.sub_apply, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul,
        hxw, hvw1, sub_self]
    obtain ⟨e₂, f₂, he₂W, hf₂W, he₂Q, hf₂Q, he₂f₂⟩ :=
      hhyp_in_perp W₂ inf_le_left (by omega) hW2_rad
    have hve₂ : B v e₂ = 0 := he₂W.1
    have hvf₂ : B v f₂ = 0 := hf₂W.1
    have he₁e₂ : B e₁ e₂ = 0 := he₂W.2.1
    have hf₁e₂ : B f₁ e₂ = 0 := he₂W.2.2
    have he₁f₂ : B e₁ f₂ = 0 := hf₂W.2.1
    have hf₁f₂ : B f₁ f₂ = 0 := hf₂W.2.2
    have hf₂e₂ : B f₂ e₂ = 1 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact he₂f₂
    have he₂₂ : B e₂ e₂ = 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, he₂Q, smul_zero]
    have hf₂₂ : B f₂ f₂ = 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hf₂Q, smul_zero]
    have he₂e₁ : B e₂ e₁ = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact he₁e₂
    have hf₂e₁ : B f₂ e₁ = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact he₁f₂
    have he₂f₁ : B e₂ f₁ = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hf₁e₂
    have hf₂f₁ : B f₂ f₁ = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hf₁f₂
    let s₁ : V := v + e₁ + (-Q v) • f₁
    let s₂ : V := v + e₂ + (-Q v) • f₂
    have hs₁_Q : Q s₁ = 0 := by
      have hQ1 : Q (v + e₁) = Q v := by
        rw [QuadraticMap.map_add Q, he₁Q, add_zero]
        change Q v + B v e₁ = Q v
        rw [hve₁, add_zero]
      have hpol : B (v + e₁) ((-Q v) • f₁) = -Q v := by
        rw [map_add, LinearMap.add_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hvf₁,
          he₁f₁, mul_zero, mul_one, zero_add]
      rw [show s₁ = (v + e₁) + (-Q v) • f₁ from rfl, QuadraticMap.map_add Q, hQ1,
        QuadraticMap.map_smul Q, hf₁Q, smul_zero, add_zero,
        show QuadraticMap.polar Q (v + e₁) ((-Q v) • f₁) = B (v + e₁) ((-Q v) • f₁) from rfl,
        hpol, add_neg_cancel]
    have hs₂_Q : Q s₂ = 0 := by
      have hQ1 : Q (v + e₂) = Q v := by
        rw [QuadraticMap.map_add Q, he₂Q, add_zero]
        change Q v + B v e₂ = Q v
        rw [hve₂, add_zero]
      have hpol : B (v + e₂) ((-Q v) • f₂) = -Q v := by
        rw [map_add, LinearMap.add_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hvf₂,
          he₂f₂, mul_zero, mul_one, zero_add]
      rw [show s₂ = (v + e₂) + (-Q v) • f₂ from rfl, QuadraticMap.map_add Q, hQ1,
        QuadraticMap.map_smul Q, hf₂Q, smul_zero, add_zero,
        show QuadraticMap.polar Q (v + e₂) ((-Q v) • f₂) = B (v + e₂) ((-Q v) • f₂) from rfl,
        hpol, add_neg_cancel]
    obtain ⟨a₁, ha₁⟩ := h_sing_fix e₁ he₁Q
    obtain ⟨b₁, hb₁⟩ := h_sing_fix f₁ hf₁Q
    obtain ⟨a₂, ha₂⟩ := h_sing_fix e₂ he₂Q
    obtain ⟨b₂, hb₂⟩ := h_sing_fix f₂ hf₂Q
    obtain ⟨c₁, hc₁⟩ := h_sing_fix s₁ hs₁_Q
    obtain ⟨c₂, hc₂⟩ := h_sing_fix s₂ hs₂_Q
    obtain ⟨τ, ha, hs⟩ := hg
    have hlin5 : LinearIndependent K ![v, e₁, f₁, e₂, f₂] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_five] at hc
      have hc2 : c 2 = 0 := by
        have := congrArg (B e₁) hc
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
        have he₁v : B e₁ v = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hve₁
        simp only [map_add, map_smul, smul_eq_mul, he₁v, he₁₁, he₁f₁, he₁e₂, he₁f₂, map_zero,
          mul_zero, mul_one, zero_add, add_zero] at this
        exact this
      have hc1 : c 1 = 0 := by
        have := congrArg (B f₁) hc
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
        have hf₁v : B f₁ v = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hvf₁
        simp only [map_add, map_smul, smul_eq_mul, hf₁v, hf₁e₁, hf₁₁, hf₁e₂, hf₁f₂, map_zero,
          mul_zero, mul_one, zero_add, add_zero] at this
        exact this
      have hc4 : c 4 = 0 := by
        have := congrArg (B e₂) hc
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
        have he₂v : B e₂ v = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hve₂
        simp only [map_add, map_smul, smul_eq_mul, he₂v, he₂e₁, he₂f₁, he₂₂, he₂f₂, map_zero,
          mul_zero, mul_one, zero_add, add_zero] at this
        exact this
      have hc3 : c 3 = 0 := by
        have := congrArg (B f₂) hc
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
        have hf₂v : B f₂ v = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hvf₂
        simp only [map_add, map_smul, smul_eq_mul, hf₂v, hf₂e₁, hf₂f₁, hf₂e₂, hf₂₂, map_zero,
          mul_zero, mul_one, zero_add, add_zero] at this
        exact this
      have hc0 : c 0 = 0 := by
        rw [hc1, hc2, hc3, hc4, zero_smul, zero_smul, zero_smul, zero_smul, add_zero, add_zero,
          add_zero, add_zero] at hc
        exact (smul_eq_zero.1 hc).resolve_right hv0
      intro i; fin_cases i <;> assumption
    have hgv1 : g v = c₁ • v + (c₁ - a₁) • e₁ + (c₁ * (-Q v) - τ (-Q v) * b₁) • f₁ := by
      have hsum : g v = g s₁ - g e₁ - τ (-Q v) • g f₁ := by
        have hgs : g s₁ = g v + g e₁ + τ (-Q v) • g f₁ := by
          change g (v + e₁ + (-Q v) • f₁) = _; rw [ha, ha, hs]
        rw [hgs]; abel
      rw [hsum, hc₁, ha₁, hb₁]; simp only [s₁]; module
    have hgv2 : g v = c₂ • v + (c₂ - a₂) • e₂ + (c₂ * (-Q v) - τ (-Q v) * b₂) • f₂ := by
      have hsum : g v = g s₂ - g e₂ - τ (-Q v) • g f₂ := by
        have hgs : g s₂ = g v + g e₂ + τ (-Q v) • g f₂ := by
          change g (v + e₂ + (-Q v) • f₂) = _; rw [ha, ha, hs]
        rw [hgs]; abel
      rw [hsum, hc₂, ha₂, hb₂]; simp only [s₂]; module
    have hcomb := linearIndependent_iff'.1 hlin5 Finset.univ
      (fun i => if i = 0 then c₁ - c₂ else if i = 1 then c₁ - a₁ else if i = 2 then
        c₁ * (-Q v) - τ (-Q v) * b₁ else if i = 3 then -(c₂ - a₂)
        else -(c₂ * (-Q v) - τ (-Q v) * b₂))
      (by
        rw [Fin.sum_univ_five]
        have hdiff : (c₁ • v + (c₁ - a₁) • e₁ + (c₁ * (-Q v) - τ (-Q v) * b₁) • f₁) -
            (c₂ • v + (c₂ - a₂) • e₂ + (c₂ * (-Q v) - τ (-Q v) * b₂) • f₂) = 0 := by
          rw [← hgv1, ← hgv2, sub_self]
        calc (c₁ - c₂) • v + (c₁ - a₁) • e₁ + (c₁ * (-Q v) - τ (-Q v) * b₁) • f₁ +
              (-(c₂ - a₂)) • e₂ + (-(c₂ * (-Q v) - τ (-Q v) * b₂)) • f₂
            = (c₁ • v + (c₁ - a₁) • e₁ + (c₁ * (-Q v) - τ (-Q v) * b₁) • f₁) -
                (c₂ • v + (c₂ - a₂) • e₂ + (c₂ * (-Q v) - τ (-Q v) * b₂) • f₂) := by module
          _ = 0 := hdiff)
    have he1_0 : c₁ - a₁ = 0 := by simpa using hcomb 1 (Finset.mem_univ 1)
    have hf1_0 : c₁ * (-Q v) - τ (-Q v) * b₁ = 0 := by simpa using hcomb 2 (Finset.mem_univ 2)
    rw [he1_0, hf1_0, zero_smul, zero_smul, add_zero, add_zero] at hgv1
    exact ⟨c₁, hgv1⟩

/-- Every finite field's automorphism group is abelian. -/
theorem finite_ringAut_comm (K : Type*) [Field K] [Fintype K] (σ₁ σ₂ : K ≃+* K) :
    σ₁.trans σ₂ = σ₂.trans σ₁ := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hu1 : ∃ k₁ : ℤ, u ^ k₁ = Units.mk0 (σ₁ (u : K)) (by simp) :=
    Subgroup.mem_zpowers_iff.1 (hu (Units.mk0 (σ₁ (u : K)) (by simp)))
  have hu2 : ∃ k₂ : ℤ, u ^ k₂ = Units.mk0 (σ₂ (u : K)) (by simp) :=
    Subgroup.mem_zpowers_iff.1 (hu (Units.mk0 (σ₂ (u : K)) (by simp)))
  obtain ⟨k₁, hk₁⟩ := hu1
  obtain ⟨k₂, hk₂⟩ := hu2
  have h1 : σ₁ (u : K) = (u : K) ^ k₁ := by
    have := congrArg (fun z : Kˣ => (z : K)) hk₁.symm
    simpa [Units.val_zpow_eq_zpow_val] using this
  have h2 : σ₂ (u : K) = (u : K) ^ k₂ := by
    have := congrArg (fun z : Kˣ => (z : K)) hk₂.symm
    simpa [Units.val_zpow_eq_zpow_val] using this
  ext x
  by_cases hx : x = 0
  · subst hx; simp
  · obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hu (Units.mk0 x hx))
    have hx_eq : x = (u : K) ^ n := by
      have := congrArg (fun z : Kˣ => (z : K)) hn.symm
      simpa [Units.val_zpow_eq_zpow_val] using this
    rw [hx_eq]
    simp only [RingEquiv.trans_apply, map_zpow₀, h1, h2]
    rw [← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
    congr 1; ring

/-- Derived-core invariance for `Sp(V, B)` (`6 ≤ dim V`): any `Sp(V, B) ≤ N ≤ ΓSp(V, B)` satisfies
`⁅⁅N, N⁆, ⁅N, N⁆⁆ = Sp(V, B)`. -/
theorem commutator2_Sp_eq_self {K V : Type*} [Field K] [Fintype K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] {B : LinearMap.BilinForm K V}
    (hBa : B.IsAlt) (hBnd : B.Nondegenerate) (hd : 6 ≤ Module.finrank K V)
    {N : Subgroup (Perm V)} (hSp : Sp K V B ≤ N) (hN : N ≤ GammaSp K V B) :
    ⁅⁅N, N⁆, ⁅N, N⁆⁆ = Sp K V B := by
  refine le_antisymm ?_ ?_
  · let S1 : Subgroup (Perm V) :=
      { carrier := {g | ∃ L : V ≃ₗ[K] V, ∃ c : K, c ≠ 0 ∧
          g = L.toEquiv ∧ ∀ x y, B (L x) (L y) = c * B x y}
        one_mem' := ⟨LinearEquiv.refl K V, 1, one_ne_zero, rfl, fun x y => (one_mul _).symm⟩
        mul_mem' := by
          rintro _ _ ⟨L₁, c₁, hc₁, rfl, h₁⟩ ⟨L₂, c₂, hc₂, rfl, h₂⟩
          exact ⟨L₂.trans L₁, c₁ * c₂, mul_ne_zero hc₁ hc₂, rfl, fun x y => by
            change B (L₁ (L₂ x)) (L₁ (L₂ y)) = c₁ * c₂ * B x y
            rw [h₁, h₂]; ring⟩
        inv_mem' := by
          rintro _ ⟨L, c, hc, rfl, h⟩
          refine ⟨L.symm, c⁻¹, inv_ne_zero hc, rfl, fun x y => ?_⟩
          have h1 := h (L.symm x) (L.symm y)
          change B (L (L.symm x)) (L (L.symm y)) = c * B (L.symm x) (L.symm y) at h1
          rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h1
          change B (L.symm x) (L.symm y) = c⁻¹ * B x y
          rw [h1, ← mul_assoc, inv_mul_cancel₀ hc, one_mul] }
    have hL1_closed : ⁅N, N⁆ ≤ S1 := by
      rw [Subgroup.commutator_le]
      intro g₁ hg₁ g₂ hg₂
      obtain ⟨σ₁, c₁, hc₁, ha₁, hs₁, hb₁⟩ := hN hg₁
      obtain ⟨σ₂, c₂, hc₂, ha₂, hs₂, hb₂⟩ := hN hg₂
      have hcommσ : σ₂.trans σ₁ = σ₁.trans σ₂ := finite_ringAut_comm K σ₂ σ₁
      have hg1_inv : ∃ (c₁' : K), c₁' ≠ 0 ∧ (∀ x y, g₁⁻¹ (x + y) = g₁⁻¹ x + g₁⁻¹ y) ∧
          (∀ (a : K) x, g₁⁻¹ (a • x) = σ₁.symm a • g₁⁻¹ x) ∧
          ∀ x y, B (g₁⁻¹ x) (g₁⁻¹ y) = c₁' * σ₁.symm (B x y) := by
        refine ⟨σ₁.symm c₁⁻¹, (map_ne_zero σ₁.symm).2 (inv_ne_zero hc₁),
          fun x y => g₁.injective (by simp [ha₁]),
          fun a x => g₁.injective (by simp [hs₁]),
          fun x y => ?_⟩
        have h := hb₁ (g₁⁻¹ x) (g₁⁻¹ y)
        simp only [perm_apply_inv_self] at h
        rw [h, map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul,
          inv_mul_cancel₀ hc₁, map_one, one_mul]
      have hg2_inv : ∃ (c₂' : K), c₂' ≠ 0 ∧ (∀ x y, g₂⁻¹ (x + y) = g₂⁻¹ x + g₂⁻¹ y) ∧
          (∀ (a : K) x, g₂⁻¹ (a • x) = σ₂.symm a • g₂⁻¹ x) ∧
          ∀ x y, B (g₂⁻¹ x) (g₂⁻¹ y) = c₂' * σ₂.symm (B x y) := by
        refine ⟨σ₂.symm c₂⁻¹, (map_ne_zero σ₂.symm).2 (inv_ne_zero hc₂),
          fun x y => g₂.injective (by simp [ha₂]),
          fun a x => g₂.injective (by simp [hs₂]),
          fun x y => ?_⟩
        have h := hb₂ (g₂⁻¹ x) (g₂⁻¹ y)
        simp only [perm_apply_inv_self] at h
        rw [h, map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul,
          inv_mul_cancel₀ hc₂, map_one, one_mul]
      obtain ⟨c₁', hc₁', ha₁', hs₁', hb₁'⟩ := hg1_inv
      obtain ⟨c₂', hc₂', ha₂', hs₂', hb₂'⟩ := hg2_inv
      have hσ_triv : ∀ a : K, σ₁ (σ₂ (σ₁.symm (σ₂.symm a))) = a := fun a => by
        have h12 : (σ₂.trans σ₁) (σ₁.symm (σ₂.symm a)) = (σ₁.trans σ₂) (σ₁.symm (σ₂.symm a)) :=
          RingEquiv.ext_iff.1 hcommσ (σ₁.symm (σ₂.symm a))
        change σ₁ (σ₂ (σ₁.symm (σ₂.symm a))) = σ₂ (σ₁ (σ₁.symm (σ₂.symm a))) at h12
        rw [h12, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
      let L : V ≃ₗ[K] V :=
        { toEquiv := ⁅g₁, g₂⁆
          map_add' := fun x y => by
            change ⁅g₁, g₂⁆ (x + y) = ⁅g₁, g₂⁆ x + ⁅g₁, g₂⁆ y
            simp only [commutatorElement_def, Perm.mul_apply, ha₁, ha₂, ha₁', ha₂']
          map_smul' := fun a x => by
            change ⁅g₁, g₂⁆ (a • x) = a • ⁅g₁, g₂⁆ x
            simp only [commutatorElement_def, Perm.mul_apply, hs₁, hs₂, hs₁', hs₂', hσ_triv] }
      have hc0 : c₁ * σ₁ (c₂ * σ₂ (c₁' * σ₁.symm c₂')) ≠ 0 :=
        mul_ne_zero hc₁ ((map_ne_zero σ₁).2 (mul_ne_zero hc₂ ((map_ne_zero σ₂).2
          (mul_ne_zero hc₁' ((map_ne_zero σ₁.symm).2 hc₂')))))
      refine ⟨L, c₁ * σ₁ (c₂ * σ₂ (c₁' * σ₁.symm c₂')), hc0, rfl, fun x y => ?_⟩
      change B (⁅g₁, g₂⁆ x) (⁅g₁, g₂⁆ y) = _
      simp only [commutatorElement_def, Perm.mul_apply, hb₁, hb₂, hb₁', hb₂', map_mul, hσ_triv]
      ring
    rw [Subgroup.commutator_le]
    intro g₁ hg₁ g₂ hg₂
    obtain ⟨L₁, c₁, hc₁, rfl, hb₁⟩ := hL1_closed hg₁
    obtain ⟨L₂, c₂, hc₂, rfl, hb₂⟩ := hL1_closed hg₂
    refine ⟨(L₂.symm.trans L₁.symm).trans (L₂.trans L₁), fun x y => ?_, ?_⟩
    · change B (L₁ (L₂ (L₁.symm (L₂.symm x)))) (L₁ (L₂ (L₁.symm (L₂.symm y)))) = B x y
      have h1_inv : ∀ u v, B (L₁.symm u) (L₁.symm v) = c₁⁻¹ * B u v := fun u v => by
        have h := hb₁ (L₁.symm u) (L₁.symm v)
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
        rw [h, ← mul_assoc, inv_mul_cancel₀ hc₁, one_mul]
      have h2_inv : ∀ u v, B (L₂.symm u) (L₂.symm v) = c₂⁻¹ * B u v := fun u v => by
        have h := hb₂ (L₂.symm u) (L₂.symm v)
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
        rw [h, ← mul_assoc, inv_mul_cancel₀ hc₂, one_mul]
      rw [hb₁, hb₂, h1_inv, h2_inv]
      calc c₁ * (c₂ * (c₁⁻¹ * (c₂⁻¹ * B x y))) = (c₁ * c₁⁻¹) * (c₂ * c₂⁻¹) * B x y := by ring
        _ = B x y := by rw [mul_inv_cancel₀ hc₁, mul_inv_cancel₀ hc₂, one_mul, one_mul]
    · ext x; rfl
  · have h1 := commutator_Sp_eq_self hd B hBa hBnd
    have h2 : Sp K V B ≤ ⁅N, N⁆ := by
      calc Sp K V B = ⁅Sp K V B, Sp K V B⁆ := h1.symm
        _ ≤ ⁅N, N⁆ := Subgroup.commutator_mono hSp hSp
    calc Sp K V B = ⁅Sp K V B, Sp K V B⁆ := h1.symm
      _ ≤ ⁅⁅N, N⁆, ⁅N, N⁆⁆ := Subgroup.commutator_mono h2 h2

/-- Derived-core invariance for `SU(V, B)` (`4 ≤ dim V`): any `SU(V, B) ≤ N ≤ ΓU(V, B)` satisfies
`⁅⁅N, N⁆, ⁅N, N⁆⁆ = SU(V, B)`. -/
theorem commutator2_SUV_eq_self (hTrans : ClassicalPolarGeneration)
    {p f d : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd : 4 ≤ d)
    {σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f)}
    (hσ_inv : σ.symm = σ) (hσ_ne : σ ≠ RingEquiv.refl _)
    {B : (Fin d → GaloisField p (2 * f)) → (Fin d → GaloisField p (2 * f)) → GaloisField p (2 * f)}
    (hB : IsHermitianForm σ B)
    {N : Subgroup (Perm (Fin d → GaloisField p (2 * f)))}
    (hSU : SUV (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B ≤ N)
    (hN : N ≤ GammaUV (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B) :
    ⁅⁅N, N⁆, ⁅N, N⁆⁆ = SUV (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B := by
  let K := GaloisField p (2 * f)
  let V := Fin d → K
  letI : Fintype K := Fintype.ofFinite K
  refine le_antisymm ?_ ?_
  · let S1 : Subgroup (Perm V) :=
      { carrier := {g | ∃ L : V ≃ₗ[K] V, ∃ c : K, c ≠ 0 ∧
          g = L.toEquiv ∧ ∀ x y, B (L x) (L y) = c * B x y}
        one_mem' := ⟨LinearEquiv.refl K V, 1, one_ne_zero, rfl, fun x y => (one_mul _).symm⟩
        mul_mem' := by
          rintro _ _ ⟨L₁, c₁, hc₁, rfl, h₁⟩ ⟨L₂, c₂, hc₂, rfl, h₂⟩
          exact ⟨L₂.trans L₁, c₁ * c₂, mul_ne_zero hc₁ hc₂, rfl, fun x y => by
            change B (L₁ (L₂ x)) (L₁ (L₂ y)) = c₁ * c₂ * B x y
            rw [h₁, h₂]; ring⟩
        inv_mem' := by
          rintro _ ⟨L, c, hc, rfl, h⟩
          refine ⟨L.symm, c⁻¹, inv_ne_zero hc, rfl, fun x y => ?_⟩
          have h1 := h (L.symm x) (L.symm y)
          change B (L (L.symm x)) (L (L.symm y)) = c * B (L.symm x) (L.symm y) at h1
          rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h1
          change B (L.symm x) (L.symm y) = c⁻¹ * B x y
          rw [h1, ← mul_assoc, inv_mul_cancel₀ hc, one_mul] }
    have hN1 : ⁅N, N⁆ ≤ S1 := by
      rw [Subgroup.commutator_le]
      intro g₁ hg₁ g₂ hg₂
      obtain ⟨hg1_gam, τ₁, c₁, hc₁, hs₁, hb₁⟩ := hN hg₁
      obtain ⟨hg2_gam, τ₂, c₂, hc₂, hs₂, hb₂⟩ := hN hg₂
      obtain ⟨_, ha₁, _⟩ := hg1_gam
      obtain ⟨_, ha₂, _⟩ := hg2_gam
      have hcommτ : τ₂.trans τ₁ = τ₁.trans τ₂ := finite_ringAut_comm K τ₂ τ₁
      have hτ_triv : ∀ a : K, τ₁ (τ₂ (τ₁.symm (τ₂.symm a))) = a := fun a => by
        have h12 : (τ₂.trans τ₁) (τ₁.symm (τ₂.symm a)) = (τ₁.trans τ₂) (τ₁.symm (τ₂.symm a)) :=
          RingEquiv.ext_iff.1 hcommτ (τ₁.symm (τ₂.symm a))
        change τ₁ (τ₂ (τ₁.symm (τ₂.symm a))) = τ₂ (τ₁ (τ₁.symm (τ₂.symm a))) at h12
        rw [h12, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
      have ha_inv : ∀ (g : Perm V) (τ : K ≃+* K),
          (∀ x y, g (x + y) = g x + g y) → (∀ (a : K) x, g (a • x) = τ a • g x) →
          (∀ x y, g⁻¹ (x + y) = g⁻¹ x + g⁻¹ y) ∧ (∀ (a : K) x, g⁻¹ (a • x) = τ.symm a • g⁻¹ x) :=
        fun g τ ha hs => ⟨fun x y => g.injective (by simp [ha]),
          fun a x => g.injective (by simp [hs])⟩
      have hb_inv : ∀ (g : Perm V) (τ : K ≃+* K) (c : K), c ≠ 0 →
          (∀ x y, B (g x) (g y) = c * τ (B x y)) →
          ∀ x y, B (g⁻¹ x) (g⁻¹ y) = τ.symm c⁻¹ * τ.symm (B x y) := by
        intro g τ c hc hb x y
        have h := hb (g⁻¹ x) (g⁻¹ y)
        simp only [perm_apply_inv_self] at h
        rw [h, map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul,
          inv_mul_cancel₀ hc, map_one, one_mul]
      obtain ⟨ha1i, hs1i⟩ := ha_inv g₁ τ₁ ha₁ hs₁
      obtain ⟨ha2i, hs2i⟩ := ha_inv g₂ τ₂ ha₂ hs₂
      have hb1i := hb_inv g₁ τ₁ c₁ hc₁ hb₁
      have hb2i := hb_inv g₂ τ₂ c₂ hc₂ hb₂
      let L : V ≃ₗ[K] V :=
        { toEquiv := ⁅g₁, g₂⁆
          map_add' := fun x y => by
            change ⁅g₁, g₂⁆ (x + y) = ⁅g₁, g₂⁆ x + ⁅g₁, g₂⁆ y
            simp only [commutatorElement_def, Perm.mul_apply, ha₁, ha₂, ha1i, ha2i]
          map_smul' := fun a x => by
            change ⁅g₁, g₂⁆ (a • x) = a • ⁅g₁, g₂⁆ x
            simp only [commutatorElement_def, Perm.mul_apply, hs₁, hs₂, hs1i, hs2i, hτ_triv] }
      have hc0 : c₁ * τ₁ (c₂ * τ₂ (τ₁.symm c₁⁻¹ * τ₁.symm (τ₂.symm c₂⁻¹))) ≠ 0 :=
        mul_ne_zero hc₁ ((map_ne_zero τ₁).2 (mul_ne_zero hc₂ ((map_ne_zero τ₂).2
          (mul_ne_zero ((map_ne_zero τ₁.symm).2 (inv_ne_zero hc₁))
            ((map_ne_zero τ₁.symm).2 ((map_ne_zero τ₂.symm).2 (inv_ne_zero hc₂)))))))
      refine ⟨L, _, hc0, rfl, fun x y => ?_⟩
      change B (⁅g₁, g₂⁆ x) (⁅g₁, g₂⁆ y) = _
      simp only [commutatorElement_def, Perm.mul_apply, hb₁, hb₂, hb1i, hb2i, map_mul, hτ_triv]
      ring
    rw [Subgroup.commutator_le]
    intro g₁ hg₁ g₂ hg₂
    obtain ⟨L₁, c₁, hc₁, rfl, hb₁⟩ := hN1 hg₁
    obtain ⟨L₂, c₂, hc₂, rfl, hb₂⟩ := hN1 hg₂
    let L := (L₂.symm.trans L₁.symm).trans (L₂.trans L₁)
    have hL_eq : ⁅L₁.toEquiv, L₂.toEquiv⁆ = L.toEquiv := by
      ext x; simp [L, commutatorElement_def, Perm.mul_apply]
    have hL_GUV : L.toEquiv ∈ GUV K V B := by
      refine ⟨L, rfl, fun x y => ?_⟩
      change B (L₁ (L₂ (L₁.symm (L₂.symm x)))) (L₁ (L₂ (L₁.symm (L₂.symm y)))) = B x y
      have h1_inv : ∀ u v, B (L₁.symm u) (L₁.symm v) = c₁⁻¹ * B u v := fun u v => by
        have h := hb₁ (L₁.symm u) (L₁.symm v)
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
        rw [h, ← mul_assoc, inv_mul_cancel₀ hc₁, one_mul]
      have h2_inv : ∀ u v, B (L₂.symm u) (L₂.symm v) = c₂⁻¹ * B u v := fun u v => by
        have h := hb₂ (L₂.symm u) (L₂.symm v)
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
        rw [h, ← mul_assoc, inv_mul_cancel₀ hc₂, one_mul]
      rw [hb₁, hb₂, h1_inv, h2_inv]
      calc c₁ * (c₂ * (c₁⁻¹ * (c₂⁻¹ * B x y))) = (c₁ * c₁⁻¹) * (c₂ * c₂⁻¹) * B x y := by ring
        _ = B x y := by rw [mul_inv_cancel₀ hc₁, mul_inv_cancel₀ hc₂, one_mul, one_mul]
    have hL_SLV : L.toEquiv ∈ SLV K V := by
      refine ⟨L, ?_, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, ← Units.val_inj, Units.val_one]
      change (L.det : K) = 1
      have hdi : ∀ E : V ≃ₗ[K] V, (E.det : K) * (E.symm.det : K) = 1 := fun E => by
        rw [← Units.val_mul, ← LinearEquiv.det_trans, E.symm_trans_self, LinearEquiv.det_refl,
          Units.val_one]
      simp only [L, LinearEquiv.det_trans, Units.val_mul]
      calc (L₁.det : K) * (L₂.det : K) * ((L₁.symm.det : K) * (L₂.symm.det : K))
          = ((L₁.det : K) * (L₁.symm.det : K)) * ((L₂.det : K) * (L₂.symm.det : K)) := by ring
        _ = 1 := by rw [hdi L₁, hdi L₂, mul_one]
    rw [hL_eq]
    exact ⟨hL_GUV, hL_SLV⟩
  · have h1 := commutator_SUV_eq_self hTrans hf hd hσ_inv hσ_ne B hB
    have h2 : SUV K V B ≤ ⁅N, N⁆ := by
      calc SUV K V B = ⁅SUV K V B, SUV K V B⁆ := h1.symm
        _ ≤ ⁅N, N⁆ := Subgroup.commutator_mono hSU hSU
    calc SUV K V B = ⁅SUV K V B, SUV K V B⁆ := h1.symm
      _ ≤ ⁅⁅N, N⁆, ⁅N, N⁆⁆ := Subgroup.commutator_mono h2 h2

/-- Derived-core invariance for `Ω(V, Q)` (`5 ≤ dim V`): any `Ω(V, Q) ≤ N ≤ ΓO(V, Q)` satisfies
`⁅⁅⁅N, N⁆, ⁅N, N⁆⁆, ⁅⁅N, N⁆, ⁅N, N⁆⁆⁆ ≤ SOV` and one further commutator equals `Ω(V, Q)`. -/
theorem commutator4_OmegaV_eq_self (hTrans : ClassicalPolarGeneration)
    {p e d : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd : 5 ≤ d)
    {Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e)}
    (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    {N : Subgroup (Perm (Fin d → GaloisField p e))}
    (hOm : OmegaV (GaloisField p e) (Fin d → GaloisField p e) Q ≤ N)
    (hN : N ≤ GammaOV (GaloisField p e) (Fin d → GaloisField p e) Q) :
    let N1 := ⁅N, N⁆
    let N2 := ⁅N1, N1⁆
    let N3 := ⁅N2, N2⁆
    ⁅N3, N3⁆ = OmegaV (GaloisField p e) (Fin d → GaloisField p e) Q := by
  let K := GaloisField p e
  let V := Fin d → K
  letI : Fintype K := Fintype.ofFinite K
  intro N1 N2 N3
  refine le_antisymm ?_ ?_
  · let S1 : Subgroup (Perm V) :=
      { carrier := {g | ∃ L : V ≃ₗ[K] V, ∃ c : K, c ≠ 0 ∧ g = L.toEquiv ∧ ∀ x, Q (L x) = c * Q x}
        one_mem' := ⟨LinearEquiv.refl K V, 1, one_ne_zero, rfl, fun x => (one_mul _).symm⟩
        mul_mem' := by
          rintro _ _ ⟨L₁, c₁, hc₁, rfl, h₁⟩ ⟨L₂, c₂, hc₂, rfl, h₂⟩
          exact ⟨L₂.trans L₁, c₁ * c₂, mul_ne_zero hc₁ hc₂, rfl, fun x => by
            change Q (L₁ (L₂ x)) = c₁ * c₂ * Q x; rw [h₁, h₂]; ring⟩
        inv_mem' := by
          rintro _ ⟨L, c, hc, rfl, h⟩
          refine ⟨L.symm, c⁻¹, inv_ne_zero hc, rfl, fun x => ?_⟩
          have h1 := h (L.symm x)
          change Q (L (L.symm x)) = c * Q (L.symm x) at h1
          rw [LinearEquiv.apply_symm_apply] at h1
          change Q (L.symm x) = c⁻¹ * Q x
          rw [h1, ← mul_assoc, inv_mul_cancel₀ hc, one_mul] }
    have hN1 : N1 ≤ S1 := by
      dsimp only [N1]; rw [Subgroup.commutator_le]
      intro g₁ hg₁ g₂ hg₂
      obtain ⟨hg1_gam, τ₁, c₁, hc₁, hs₁, hq₁⟩ := hN hg₁
      obtain ⟨hg2_gam, τ₂, c₂, hc₂, hs₂, hq₂⟩ := hN hg₂
      obtain ⟨_, ha₁, _⟩ := hg1_gam
      obtain ⟨_, ha₂, _⟩ := hg2_gam
      have hcommτ : τ₂.trans τ₁ = τ₁.trans τ₂ := finite_ringAut_comm K τ₂ τ₁
      have hτ_triv : ∀ a : K, τ₁ (τ₂ (τ₁.symm (τ₂.symm a))) = a := fun a => by
        have h12 : (τ₂.trans τ₁) (τ₁.symm (τ₂.symm a)) = (τ₁.trans τ₂) (τ₁.symm (τ₂.symm a)) :=
          RingEquiv.ext_iff.1 hcommτ (τ₁.symm (τ₂.symm a))
        change τ₁ (τ₂ (τ₁.symm (τ₂.symm a))) = τ₂ (τ₁ (τ₁.symm (τ₂.symm a))) at h12
        rw [h12, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
      have ha_inv : ∀ (g : Perm V) (τ : K ≃+* K),
          (∀ x y, g (x + y) = g x + g y) → (∀ (a : K) x, g (a • x) = τ a • g x) →
          (∀ x y, g⁻¹ (x + y) = g⁻¹ x + g⁻¹ y) ∧ (∀ (a : K) x, g⁻¹ (a • x) = τ.symm a • g⁻¹ x) :=
        fun g τ ha hs => ⟨fun x y => g.injective (by simp [ha]),
          fun a x => g.injective (by simp [hs])⟩
      have hq_inv : ∀ (g : Perm V) (τ : K ≃+* K) (c : K), c ≠ 0 →
          (∀ x, Q (g x) = c * τ (Q x)) →
          ∀ x, Q (g⁻¹ x) = τ.symm c⁻¹ * τ.symm (Q x) := by
        intro g τ c hc hq x
        have h := hq (g⁻¹ x)
        simp only [perm_apply_inv_self] at h
        rw [h, map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul,
          inv_mul_cancel₀ hc, map_one, one_mul]
      obtain ⟨ha1i, hs1i⟩ := ha_inv g₁ τ₁ ha₁ hs₁
      obtain ⟨ha2i, hs2i⟩ := ha_inv g₂ τ₂ ha₂ hs₂
      have hq1i := hq_inv g₁ τ₁ c₁ hc₁ hq₁
      have hq2i := hq_inv g₂ τ₂ c₂ hc₂ hq₂
      let L : V ≃ₗ[K] V :=
        { toEquiv := ⁅g₁, g₂⁆
          map_add' := fun x y => by
            change ⁅g₁, g₂⁆ (x + y) = ⁅g₁, g₂⁆ x + ⁅g₁, g₂⁆ y
            simp only [commutatorElement_def, Perm.mul_apply, ha₁, ha₂, ha1i, ha2i]
          map_smul' := fun a x => by
            change ⁅g₁, g₂⁆ (a • x) = a • ⁅g₁, g₂⁆ x
            simp only [commutatorElement_def, Perm.mul_apply, hs₁, hs₂, hs1i, hs2i, hτ_triv] }
      have hc0 : c₁ * τ₁ (c₂ * τ₂ (τ₁.symm c₁⁻¹ * τ₁.symm (τ₂.symm c₂⁻¹))) ≠ 0 :=
        mul_ne_zero hc₁ ((map_ne_zero τ₁).2 (mul_ne_zero hc₂ ((map_ne_zero τ₂).2
          (mul_ne_zero ((map_ne_zero τ₁.symm).2 (inv_ne_zero hc₁))
            ((map_ne_zero τ₁.symm).2 ((map_ne_zero τ₂.symm).2 (inv_ne_zero hc₂)))))))
      refine ⟨L, _, hc0, rfl, fun x => ?_⟩
      change Q (⁅g₁, g₂⁆ x) = _
      simp only [commutatorElement_def, Perm.mul_apply, hq₁, hq₂, hq1i, hq2i, map_mul, hτ_triv]
      ring
    have hN2 : N2 ≤ GOV K V Q := by
      dsimp only [N2]; rw [Subgroup.commutator_le]
      intro g₁ hg₁ g₂ hg₂
      obtain ⟨L₁, c₁, hc₁, rfl, hq₁⟩ := hN1 hg₁
      obtain ⟨L₂, c₂, hc₂, rfl, hq₂⟩ := hN1 hg₂
      let L := (L₂.symm.trans L₁.symm).trans (L₂.trans L₁)
      refine ⟨L, by ext x; simp [L, commutatorElement_def, Perm.mul_apply], fun x => ?_⟩
      change Q (L₁ (L₂ (L₁.symm (L₂.symm x)))) = Q x
      have h1i : ∀ u, Q (L₁.symm u) = c₁⁻¹ * Q u := fun u => by
        have h := hq₁ (L₁.symm u)
        rw [LinearEquiv.apply_symm_apply] at h
        rw [h, ← mul_assoc, inv_mul_cancel₀ hc₁, one_mul]
      have h2i : ∀ u, Q (L₂.symm u) = c₂⁻¹ * Q u := fun u => by
        have h := hq₂ (L₂.symm u)
        rw [LinearEquiv.apply_symm_apply] at h
        rw [h, ← mul_assoc, inv_mul_cancel₀ hc₂, one_mul]
      rw [hq₁, hq₂, h1i, h2i]
      calc c₁ * (c₂ * (c₁⁻¹ * (c₂⁻¹ * Q x))) = (c₁ * c₁⁻¹) * (c₂ * c₂⁻¹) * Q x := by ring
        _ = Q x := by rw [mul_inv_cancel₀ hc₁, mul_inv_cancel₀ hc₂, one_mul, one_mul]
    have hN3 : N3 ≤ SOV K V Q := by
      dsimp only [N3]; rw [Subgroup.commutator_le]
      intro g₁ hg₁ g₂ hg₂
      have hGOV_mem : ⁅g₁, g₂⁆ ∈ GOV K V Q := by
        rw [commutatorElement_def]
        exact (GOV K V Q).mul_mem ((GOV K V Q).mul_mem ((GOV K V Q).mul_mem (hN2 hg₁) (hN2 hg₂))
          ((GOV K V Q).inv_mem (hN2 hg₁))) ((GOV K V Q).inv_mem (hN2 hg₂))
      obtain ⟨L₁, rfl, -⟩ := hN2 hg₁
      obtain ⟨L₂, rfl, -⟩ := hN2 hg₂
      let L := (L₂.symm.trans L₁.symm).trans (L₂.trans L₁)
      have hL_SLV : ⁅L₁.toEquiv, L₂.toEquiv⁆ ∈ SLV K V := by
        refine ⟨L, ?_, Equiv.ext fun _ => rfl⟩
        rw [SetLike.mem_coe, MonoidHom.mem_ker, ← Units.val_inj, Units.val_one]
        change (L.det : K) = 1
        have hdi : ∀ E : V ≃ₗ[K] V, (E.det : K) * (E.symm.det : K) = 1 := fun E => by
          rw [← Units.val_mul, ← LinearEquiv.det_trans, E.symm_trans_self, LinearEquiv.det_refl,
            Units.val_one]
        simp only [L, LinearEquiv.det_trans, Units.val_mul]
        calc (L₁.det : K) * (L₂.det : K) * ((L₁.symm.det : K) * (L₂.symm.det : K))
            = ((L₁.det : K) * (L₁.symm.det : K)) * ((L₂.det : K) * (L₂.symm.det : K)) := by ring
          _ = 1 := by rw [hdi L₁, hdi L₂, mul_one]
      exact ⟨hGOV_mem, hL_SLV⟩
    exact (Subgroup.commutator_mono hN3 hN3).trans (le_of_eq rfl)
  · have h1 := commutator_OmegaV_eq_self hTrans he hd Q hQnd
    have hm1 : OmegaV K V Q ≤ N1 := by
      calc OmegaV K V Q = ⁅OmegaV K V Q, OmegaV K V Q⁆ := h1.symm
        _ ≤ ⁅N, N⁆ := Subgroup.commutator_mono hOm hOm
    have hm2 : OmegaV K V Q ≤ N2 := by
      calc OmegaV K V Q = ⁅OmegaV K V Q, OmegaV K V Q⁆ := h1.symm
        _ ≤ ⁅N1, N1⁆ := Subgroup.commutator_mono hm1 hm1
    have hm3 : OmegaV K V Q ≤ N3 := by
      calc OmegaV K V Q = ⁅OmegaV K V Q, OmegaV K V Q⁆ := h1.symm
        _ ≤ ⁅N2, N2⁆ := Subgroup.commutator_mono hm2 hm2
    calc OmegaV K V Q = ⁅OmegaV K V Q, OmegaV K V Q⁆ := h1.symm
      _ ≤ ⁅N3, N3⁆ := Subgroup.commutator_mono hm3 hm3

/-- Derived-core invariance for `A_c` (`c ≥ 7`) acting on `DeletedPermModule K c`:
if `S_mat ⊴ M ≤ GL(DeletedPermModule K c)` with `S_mat = deletedPermLinear '' A_c`, then
`⁅M, M⁆ = S_mat`. -/
theorem commutator_deletedPerm_eq_self {K : Type*} [Field K] {c : ℕ} (hc : 7 ≤ c)
    {M S_mat : Subgroup (Perm (DeletedPermModule K c))}
    (hS_le : S_mat ≤ M) (hM_le : M ≤ GLV K (DeletedPermModule K c))
    (hnorm : (S_mat.subgroupOf M).Normal)
    (hS_eq : ∀ g : Perm (DeletedPermModule K c), g ∈ S_mat ↔
      ∃ τ : alternatingGroup (Fin c),
        g = (deletedPermLinear K c (τ : Perm (Fin c))).toEquiv) :
    ⁅M, M⁆ = S_mat := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.commutator_le]
    intro g₁ hg₁ g₂ hg₂
    have hM_norm : ∀ g ∈ M, ∃ (u : Kˣ) (σ : Perm (Fin c)),
        ∀ x, g x = (u : K) • deletedPermLinear K c σ x := by
      intro g hg
      obtain ⟨L, rfl⟩ := hM_le hg
      refine deletedPerm_normalizer_hom hc L fun τ => ?_
      have hτ_mem : (deletedPermLinear K c (τ : Perm (Fin c))).toEquiv ∈ S_mat :=
        (hS_eq _).2 ⟨τ, rfl⟩
      have hconj_in : L.toEquiv * (deletedPermLinear K c (τ : Perm (Fin c))).toEquiv *
          L.toEquiv⁻¹ ∈ S_mat := by
        have hm := hnorm.conj_mem ⟨_, hS_le hτ_mem⟩ hτ_mem ⟨L.toEquiv, hg⟩
        simpa [Subgroup.mem_subgroupOf] using hm
      obtain ⟨τ', hτ'eq⟩ := (hS_eq _).1 hconj_in
      refine ⟨τ', LinearMap.ext fun x => ?_⟩
      have hx := congrArg (fun p : Perm (DeletedPermModule K c) => p x) hτ'eq
      simpa [Perm.mul_apply] using hx
    obtain ⟨u₁, σ₁, h1⟩ := hM_norm g₁ hg₁
    obtain ⟨u₂, σ₂, h2⟩ := hM_norm g₂ hg₂
    have h1i : ∀ x, g₁⁻¹ x = (u₁⁻¹ : K) • deletedPermLinear K c σ₁⁻¹ x := by
      intro x
      apply g₁.injective
      rw [perm_apply_inv_self, h1, map_smul, smul_smul, mul_inv_cancel₀ u₁.ne_zero, one_smul]
      have hid : ((deletedPermLinear K c σ₁) * (deletedPermLinear K c σ₁⁻¹)) x = x := by
        rw [← map_mul, mul_inv_cancel, map_one]; rfl
      exact hid.symm
    have h2i : ∀ x, g₂⁻¹ x = (u₂⁻¹ : K) • deletedPermLinear K c σ₂⁻¹ x := by
      intro x
      apply g₂.injective
      rw [perm_apply_inv_self, h2, map_smul, smul_smul, mul_inv_cancel₀ u₂.ne_zero, one_smul]
      have hid : ((deletedPermLinear K c σ₂) * (deletedPermLinear K c σ₂⁻¹)) x = x := by
        rw [← map_mul, mul_inv_cancel, map_one]; rfl
      exact hid.symm
    have hσ_comm_alt : ⁅σ₁, σ₂⁆ ∈ alternatingGroup (Fin c) := by
      change Perm.sign ⁅σ₁, σ₂⁆ = 1
      rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
      rcases Int.units_eq_one_or (Perm.sign σ₁) with hs1 | hs1 <;>
        rcases Int.units_eq_one_or (Perm.sign σ₂) with hs2 | hs2 <;>
        simp [hs1, hs2]
    refine (hS_eq _).2 ⟨⟨⁅σ₁, σ₂⁆, hσ_comm_alt⟩, ?_⟩
    ext x
    simp only [commutatorElement_def, Perm.mul_apply, h1, h2, h1i, h2i, map_smul, smul_smul]
    have hu : (u₁ : K) * ((u₁ : K)⁻¹ * ((u₂ : K) * (u₂ : K)⁻¹)) = 1 := by
      rw [mul_inv_cancel₀ u₂.ne_zero, mul_one, mul_inv_cancel₀ u₁.ne_zero]
    rw [show (u₁ : K) * ((u₂ : K) * ((u₁ : K)⁻¹ * (u₂ : K)⁻¹)) =
        (u₁ : K) * ((u₁ : K)⁻¹ * ((u₂ : K) * (u₂ : K)⁻¹)) from by ring, hu, one_smul]
    have hcomp_mul : ∀ a b : Perm (Fin c), ∀ y : DeletedPermModule K c,
        (deletedPermLinear K c a) ((deletedPermLinear K c b) y) = deletedPermLinear K c (a * b) y :=
      fun a b y => by rw [map_mul]; rfl
    change _ = deletedPermLinear K c (σ₁ * σ₂ * σ₁⁻¹ * σ₂⁻¹) x
    rw [← hcomp_mul, ← hcomp_mul, ← hcomp_mul]
  · have hA5 : ⁅(⊤ : Subgroup (alternatingGroup (Fin c))),
        (⊤ : Subgroup (alternatingGroup (Fin c)))⁆ = ⊤ :=
      commutator_alternating_eq_top (by omega)
    intro g hg
    obtain ⟨τ, rfl⟩ := (hS_eq g).1 hg
    clear hg
    have hτ_mem : τ ∈ ⁅(⊤ : Subgroup (alternatingGroup (Fin c))),
        (⊤ : Subgroup (alternatingGroup (Fin c)))⁆ := by
      rw [hA5]; trivial
    induction hτ_mem using Subgroup.closure_induction with
    | mem _ h =>
      obtain ⟨a, _, b, _, rfl⟩ := h
      have ha : (deletedPermLinear K c (a : Perm (Fin c))).toEquiv ∈ S_mat :=
        (hS_eq _).2 ⟨a, rfl⟩
      have hb : (deletedPermLinear K c (b : Perm (Fin c))).toEquiv ∈ S_mat :=
        (hS_eq _).2 ⟨b, rfl⟩
      have heq : (deletedPermLinear K c ((⁅a, b⁆ : alternatingGroup (Fin c)) : Perm (Fin c))).toEquiv =
          ⁅(deletedPermLinear K c (a : Perm (Fin c))).toEquiv,
           (deletedPermLinear K c (b : Perm (Fin c))).toEquiv⁆ := by
        ext x
        rw [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul,
          Subgroup.coe_inv, Subgroup.coe_inv, map_mul, map_mul, map_mul, map_inv, map_inv]
        rfl
      rw [heq]
      exact Subgroup.commutator_mem_commutator (hS_le ha) (hS_le hb)
    | one =>
      change (deletedPermLinear K c 1).toEquiv ∈ ⁅M, M⁆
      rw [map_one]
      exact Subgroup.one_mem _
    | mul a b _ _ ha hb =>
      have heq : (deletedPermLinear K c (((a * b : alternatingGroup (Fin c)) : Perm (Fin c)))).toEquiv =
          (deletedPermLinear K c (a : Perm (Fin c))).toEquiv *
          (deletedPermLinear K c (b : Perm (Fin c))).toEquiv := by
        ext x; simp [map_mul, Perm.mul_apply]
      rw [heq]; exact Subgroup.mul_mem _ ha hb
    | inv a _ ha =>
      have heq : (deletedPermLinear K c (((a⁻¹ : alternatingGroup (Fin c)) : Perm (Fin c)))).toEquiv =
          ((deletedPermLinear K c (a : Perm (Fin c))).toEquiv)⁻¹ := by
        ext x; simp [map_inv]
      rw [heq]; exact Subgroup.inv_mem _ ha

end CentralizersAndCores

/-! ### Part 2c: Simplicity of `PSL_d(K)` (`3 ≤ d`) and `PSp_d(K)` (`6 ≤ d`) via Iwasawa's Lemma -/

section SimpleClassical

open scoped commutatorElement Pointwise

private lemma iwasawa_isSimpleGroup {G Ω : Type*} [Group G] [MulAction G Ω]
    (hprim : IsPreprimitive G Ω) (hfaith : FaithfulSMul G Ω)
    (hperf : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤)
    (A : Ω → Subgroup G)
    (hA_le : ∀ x : Ω, A x ≤ MulAction.stabilizer G x)
    (hA_ab : ∀ x : Ω, ∀ a b : A x, a * b = b * a)
    (hA_norm : ∀ (x : Ω) (g : G) (a : G), a ∈ A x → g * a * g⁻¹ ∈ A (g • x))
    (hA_gen : Subgroup.closure (⋃ x : Ω, (A x : Set G)) = ⊤)
    (hG_nt : Nontrivial G) :
    IsSimpleGroup G := by
  haveI := hG_nt
  refine ⟨fun N hN => ?_⟩
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  · refine Or.inr ?_
    have hG_ne1 : ∃ n ∈ N, n ≠ (1 : G) := by
      by_contra h
      push Not at h
      exact hbot (eq_bot_iff.2 fun n hn => h n hn)
    obtain ⟨n₀, hn₀, hn₀1⟩ := hG_ne1
    obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Ω, n₀ • y₀ ≠ y₀ := by
      by_contra h
      push Not at h
      exact hn₀1 (hfaith.eq_of_smul_eq_smul fun a => (h a).trans (one_smul G a).symm)
    have hinv_conj : ∀ a ∈ N, ∀ g : G, g⁻¹ * a * g ∈ N := fun a ha g => by
      simpa [inv_inv] using hN.conj_mem a ha g⁻¹
    let x₀ : Ω := y₀
    let S : Set Ω := {w | ∃ n ∈ N, n • x₀ = w}
    have hS_block : MulAction.IsBlock G S := by
      rw [MulAction.isBlock_iff_smul_eq_smul_of_nonempty]
      rintro g₁ g₂ ⟨z, hz₁, hz₂⟩
      rw [Set.mem_smul_set_iff_inv_smul_mem] at hz₁ hz₂
      rcases hz₁ with ⟨n₁, hn₁, hn₁eq⟩
      rcases hz₂ with ⟨n₂, hn₂, hn₂eq⟩
      have h12 : ∃ m ∈ N, m • (g₁ • x₀) = g₂ • x₀ := by
        refine ⟨(g₂ * n₂⁻¹ * g₂⁻¹) * (g₁ * n₁ * g₁⁻¹),
          N.mul_mem (hN.conj_mem _ (N.inv_mem hn₂) _) (hN.conj_mem _ hn₁ _), ?_⟩
        have h1 : (g₁ * n₁ * g₁⁻¹) • (g₁ • x₀) = z := by
          rw [mul_smul, mul_smul, inv_smul_smul, hn₁eq, smul_inv_smul]
        have h2 : (g₂ * n₂⁻¹ * g₂⁻¹) • z = g₂ • x₀ := by
          rw [mul_smul, mul_smul, ← hn₂eq, inv_smul_smul]
        rw [mul_smul, h1, h2]
      rcases h12 with ⟨m, hm, hmeq⟩
      ext w
      rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_smul_set_iff_inv_smul_mem]
      constructor
      · rintro ⟨n, hn, hnw⟩
        refine ⟨g₂⁻¹ * (g₁ * n * g₁⁻¹) * m⁻¹ * g₂, ?_, ?_⟩
        · have hmem : (g₁ * n * g₁⁻¹) * m⁻¹ ∈ N :=
            N.mul_mem (hN.conj_mem _ hn _) (N.inv_mem hm)
          simpa [mul_assoc] using hinv_conj _ hmem g₂
        · calc (g₂⁻¹ * (g₁ * n * g₁⁻¹) * m⁻¹ * g₂) • x₀
              = g₂⁻¹ • ((g₁ * n * g₁⁻¹) • (m⁻¹ • (g₂ • x₀))) := by simp only [mul_smul]
            _ = g₂⁻¹ • ((g₁ * n * g₁⁻¹) • (g₁ • x₀)) := by rw [← hmeq, inv_smul_smul]
            _ = g₂⁻¹ • (g₁ • (n • x₀)) := by simp only [mul_smul, inv_smul_smul]
            _ = g₂⁻¹ • (g₁ • (g₁⁻¹ • w)) := by rw [hnw]
            _ = g₂⁻¹ • w := by rw [smul_inv_smul]
      · rintro ⟨n, hn, hnw⟩
        refine ⟨g₁⁻¹ * (g₂ * n * g₂⁻¹) * m * g₁, ?_, ?_⟩
        · have hmem : (g₂ * n * g₂⁻¹) * m ∈ N :=
            N.mul_mem (hN.conj_mem _ hn _) hm
          simpa [mul_assoc] using hinv_conj _ hmem g₁
        · calc (g₁⁻¹ * (g₂ * n * g₂⁻¹) * m * g₁) • x₀
              = g₁⁻¹ • ((g₂ * n * g₂⁻¹) • (m • (g₁ • x₀))) := by simp only [mul_smul]
            _ = g₁⁻¹ • ((g₂ * n * g₂⁻¹) • (g₂ • x₀)) := by rw [hmeq]
            _ = g₁⁻¹ • (g₂ • (n • x₀)) := by simp only [mul_smul, inv_smul_smul]
            _ = g₁⁻¹ • (g₂ • (g₂⁻¹ • w)) := by rw [hnw]
            _ = g₁⁻¹ • w := by rw [smul_inv_smul]
    have hx₀_mem : x₀ ∈ S := ⟨1, N.one_mem, one_smul G x₀⟩
    have hny_mem : n₀ • x₀ ∈ S := ⟨n₀, hn₀, rfl⟩
    have hS_univ : S = Set.univ := by
      rcases hprim.isTrivialBlock_of_isBlock hS_block with hsub | huniv
      · exact absurd (hsub hny_mem hx₀_mem) hy₀
      · exact huniv
    have hN_trans : ∀ y : Ω, ∃ n ∈ N, n • x₀ = y := fun y => by
      change y ∈ S
      rw [hS_univ]
      exact Set.mem_univ y
    let K : Subgroup G := N ⊔ A x₀
    have hK_norm : K.Normal := by
      refine ⟨fun k hk g => ?_⟩
      obtain ⟨n, hn, hnx⟩ := hN_trans (g • x₀)
      let s : G := n⁻¹ * g
      have hs_stab : s ∈ MulAction.stabilizer G x₀ := by
        change (n⁻¹ * g) • x₀ = x₀
        rw [mul_smul, ← hnx, inv_smul_smul]
      have hg_eq : g = n * s := by simp [s]
      have hconj_s : ∀ z ∈ K, s * z * s⁻¹ ∈ K := by
        intro z hz
        dsimp only [K] at hz ⊢
        rw [Subgroup.sup_eq_closure] at hz ⊢
        induction hz using Subgroup.closure_induction with
        | mem y hy =>
          rcases hy with hyN | hyA
          · exact Subgroup.subset_closure (Or.inl (hN.conj_mem _ hyN _))
          · have hyAx : s * y * s⁻¹ ∈ A x₀ := by
              have h := hA_norm x₀ s y hyA
              rwa [show s • x₀ = x₀ from hs_stab] at h
            exact Subgroup.subset_closure (Or.inr hyAx)
        | one => simp
        | mul a b _ _ ha hb =>
          have hmul : s * (a * b) * s⁻¹ = (s * a * s⁻¹) * (s * b * s⁻¹) := by group
          rw [hmul]; exact Subgroup.mul_mem _ ha hb
        | inv a _ ha =>
          have hinv : s * a⁻¹ * s⁻¹ = (s * a * s⁻¹)⁻¹ := by group
          rw [hinv]; exact Subgroup.inv_mem _ ha
      have hn_mem : n ∈ K := (le_sup_left : N ≤ K) hn
      rw [hg_eq]
      have hconj_g : (n * s) * k * (n * s)⁻¹ = n * (s * k * s⁻¹) * n⁻¹ := by group
      rw [hconj_g]
      exact K.mul_mem (K.mul_mem hn_mem (hconj_s k hk)) (K.inv_mem hn_mem)
    have hK_top : K = ⊤ := by
      rw [eq_top_iff, ← hA_gen, Subgroup.closure_le]
      intro a ha
      rw [Set.mem_iUnion] at ha
      rcases ha with ⟨x, hax⟩
      obtain ⟨g, hg⟩ := hprim.exists_smul_eq x₀ x
      have hconj : g⁻¹ * a * g ∈ A x₀ := by
        have h := hA_norm x g⁻¹ a hax
        have hgx : g⁻¹ • x = x₀ := by rw [← hg, inv_smul_smul]
        rw [hgx] at h
        simpa [inv_inv] using h
      have haK : g * (g⁻¹ * a * g) * g⁻¹ ∈ K :=
        hK_norm.conj_mem _ ((le_sup_right : A x₀ ≤ K) hconj) _
      simpa [mul_assoc] using haK
    have hquot_map : (A x₀).map (QuotientGroup.mk' N) = ⊤ := by
      rw [eq_top_iff]
      rintro q -
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
      have hgK : g ∈ N ⊔ A x₀ := by
        change g ∈ K
        rw [hK_top]; trivial
      rw [Subgroup.sup_eq_closure] at hgK
      induction hgK using Subgroup.closure_induction with
      | mem y hy =>
        rcases hy with hyN | hyA
        · have h1 : QuotientGroup.mk' N y = 1 :=
            (QuotientGroup.eq_one_iff y).2 hyN
          rw [h1]; exact Subgroup.one_mem _
        · exact ⟨y, hyA, rfl⟩
      | one => simp
      | mul a b _ _ ha hb => rw [map_mul]; exact Subgroup.mul_mem _ ha hb
      | inv a _ ha => rw [map_inv]; exact Subgroup.inv_mem _ ha
    have hcomm_N : ∀ g₁ g₂ : G, ⁅g₁, g₂⁆ ∈ N := by
      intro g₁ g₂
      have ha₁ : QuotientGroup.mk' N g₁ ∈ (A x₀).map (QuotientGroup.mk' N) := by
        rw [hquot_map]; trivial
      have ha₂ : QuotientGroup.mk' N g₂ ∈ (A x₀).map (QuotientGroup.mk' N) := by
        rw [hquot_map]; trivial
      obtain ⟨a₁, ha₁A, hq₁⟩ := ha₁
      obtain ⟨a₂, ha₂A, hq₂⟩ := ha₂
      rw [← QuotientGroup.eq_one_iff]
      change (QuotientGroup.mk' N) ⁅g₁, g₂⁆ = 1
      rw [map_commutatorElement, ← hq₁, ← hq₂, commutatorElement_eq_one_iff_mul_comm]
      have hmul_ab := congrArg Subtype.val (hA_ab x₀ ⟨a₁, ha₁A⟩ ⟨a₂, ha₂A⟩)
      change a₁ * a₂ = a₂ * a₁ at hmul_ab
      rw [← map_mul, ← map_mul, hmul_ab]
    rw [eq_top_iff, ← hperf, Subgroup.commutator_le]
    intro a _ b _
    exact hcomm_N a b

/-- `PSL_d(K)` is simple for `3 ≤ d`. -/
theorem PSL_isSimpleGroup {K : Type*} [Field K] {d : ℕ} (hd : 3 ≤ d) :
    IsSimpleGroup (PSL K (Fin d → K)) := by
  classical
  let V := Fin d → K
  let _ : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  let fproj : SLV K V →* PSL K V :=
    ((projHom K V).comp (Subgroup.inclusion ((SLV_le_GLV K V).trans (GLV_le_GammaL K V)))).codRestrict
      (PSL K V) fun x => by
        rw [PSL_eq_map]
        exact ⟨⟨x.1, GLV_le_GammaL K V (SLV_le_GLV K V x.2)⟩, x.2, rfl⟩
  have hfproj_surj : Function.Surjective fproj := by
    rintro ⟨π, hπ⟩
    rw [PSL_eq_map] at hπ
    obtain ⟨⟨g, hg⟩, hgS, rfl⟩ := hπ
    exact ⟨⟨g, hgS⟩, rfl⟩
  have h2trans : ∀ x₁ x₂ y₁ y₂ : ℙ K V, x₁ ≠ x₂ → y₁ ≠ y₂ →
      ∃ π : PSL K V, (π : Perm (ℙ K V)) x₁ = y₁ ∧ (π : Perm (ℙ K V)) x₂ = y₂ := by
    intro x₁ x₂ y₁ y₂ hx hy
    have hli_x : LinearIndependent K ![x₁.rep, x₂.rep] := by
      rw [linearIndependent_fin2]
      refine ⟨x₂.rep_ne_zero, fun a ha => hx ?_⟩
      apply Projectivization.mk_rep x₁ |>.symm.trans
      rw [← Projectivization.mk_rep x₂]
      exact (Projectivization.mk_eq_mk_iff' K x₁.rep x₂.rep x₁.rep_ne_zero x₂.rep_ne_zero).2
        ⟨a, by simpa using ha⟩
    have hli_y : LinearIndependent K ![y₁.rep, y₂.rep] := by
      rw [linearIndependent_fin2]
      refine ⟨y₂.rep_ne_zero, fun a ha => hy ?_⟩
      apply Projectivization.mk_rep y₁ |>.symm.trans
      rw [← Projectivization.mk_rep y₂]
      exact (Projectivization.mk_eq_mk_iff' K y₁.rep y₂.rep y₁.rep_ne_zero y₂.rep_ne_zero).2
        ⟨a, by simpa using ha⟩
    have hntop : Submodule.span K (Set.range ![x₁.rep, x₂.rep]) ≠ ⊤ := by
      intro htop
      have hdim := finrank_span_eq_card hli_x
      rw [htop, finrank_top, Fintype.card_fin, Module.finrank_fin_fun] at hdim
      omega
    obtain ⟨L, hdet, hL⟩ := exists_SL_map_family_of_ne_top hli_x hli_y hntop
    have hL_SLV : L.toEquiv ∈ SLV K V := ⟨L, by
      rw [SetLike.mem_coe, MonoidHom.mem_ker, hdet], rfl⟩
    refine ⟨fproj ⟨L.toEquiv, hL_SLV⟩, ?_, ?_⟩
    · have h0 : L x₁.rep = y₁.rep := hL 0
      have h0_ne : L.toEquiv x₁.rep ≠ 0 := by rw [LinearEquiv.coe_toEquiv, h0]; exact y₁.rep_ne_zero
      change projPerm ⟨L.toEquiv, GLV_le_GammaL K V (SLV_le_GLV K V hL_SLV)⟩ x₁ = y₁
      rw [← Projectivization.mk_rep x₁, ← Projectivization.mk_rep y₁,
        projPerm_mk _ _ _ h0_ne]
      exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨1, by simpa using h0.symm⟩
    · have h1 : L x₂.rep = y₂.rep := hL 1
      have h1_ne : L.toEquiv x₂.rep ≠ 0 := by rw [LinearEquiv.coe_toEquiv, h1]; exact y₂.rep_ne_zero
      change projPerm ⟨L.toEquiv, GLV_le_GammaL K V (SLV_le_GLV K V hL_SLV)⟩ x₂ = y₂
      rw [← Projectivization.mk_rep x₂, ← Projectivization.mk_rep y₂,
        projPerm_mk _ _ _ h1_ne]
      exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨1, by simpa using h1.symm⟩
  haveI htrans : MulAction.IsPretransitive (PSL K V) (ℙ K V) := ⟨fun x y => by
    by_cases hxy : x = y
    · subst hxy; exact ⟨1, one_smul _ _⟩
    · obtain ⟨π, h1, _⟩ := h2trans x y y x hxy (Ne.symm hxy)
      exact ⟨π, h1⟩⟩
  have hprim : IsPreprimitive (PSL K V) (ℙ K V) := ⟨fun {B} hB => by
    by_cases hsub : (B : Set (ℙ K V)).Subsingleton
    · exact Or.inl hsub
    · refine Or.inr ?_
      rw [Set.not_subsingleton_iff] at hsub
      obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hsub
      rw [Set.eq_univ_iff_forall]
      intro w
      by_cases hwx : w = x₁
      · subst hwx; exact hx₁
      · obtain ⟨π, h1, h2⟩ := h2trans x₁ x₂ x₁ w hne (Ne.symm hwx)
        have hmem : (π • B ∩ (1 : PSL K V) • B).Nonempty :=
          ⟨x₁, Set.mem_smul_set.2 ⟨x₁, hx₁, h1⟩, by rw [one_smul]; exact hx₁⟩
        have hsmul := (MulAction.isBlock_iff_smul_eq_smul_of_nonempty.1 hB) hmem
        rw [one_smul] at hsmul
        have hw_mem : w ∈ π • B := Set.mem_smul_set.2 ⟨x₂, hx₂, h2⟩
        rwa [hsmul] at hw_mem⟩
  have hfaith : FaithfulSMul (PSL K V) (ℙ K V) :=
    ⟨fun h => Subtype.ext (Equiv.ext h)⟩
  have hperf : ⁅(⊤ : Subgroup (PSL K V)), (⊤ : Subgroup (PSL K V))⁆ = ⊤ := by
    refine le_antisymm le_top ?_
    rintro π -
    obtain ⟨g, rfl⟩ := hfproj_surj π
    have hg : g.1 ∈ ⁅SLV K V, SLV K V⁆ := by
      rw [commutator_SLV_eq_self K hd]; exact g.2
    have hg' : g ∈ ⁅(⊤ : Subgroup (SLV K V)), (⊤ : Subgroup (SLV K V))⁆ := by
      let g0 : Perm V := g.1
      have hg0 : g0 ∈ ⁅SLV K V, SLV K V⁆ := hg
      suffices ∀ x, x ∈ ⁅SLV K V, SLV K V⁆ → ∀ hx : x ∈ SLV K V,
          (⟨x, hx⟩ : SLV K V) ∈ ⁅(⊤ : Subgroup (SLV K V)), (⊤ : Subgroup (SLV K V))⁆ from
        this g0 hg0 g.2
      intro x hx
      induction hx using Subgroup.closure_induction with
      | mem y hy =>
        obtain ⟨a, ha, b, hb, rfl⟩ := hy
        intro hab
        have heq : (⟨⁅a, b⁆, hab⟩ : SLV K V) = ⁅(⟨a, ha⟩ : SLV K V), ⟨b, hb⟩⁆ := by
          apply Subtype.ext; simp [commutatorElement_def]
        rw [heq]
        exact Subgroup.commutator_mem_commutator trivial trivial
      | one => intro h1; exact Subgroup.one_mem _
      | mul a b ha hb iha ihb =>
        have hcl := (Subgroup.commutator_le.2 fun a ha b hb =>
          (SLV K V).mul_mem ((SLV K V).mul_mem ((SLV K V).mul_mem ha hb)
            ((SLV K V).inv_mem ha)) ((SLV K V).inv_mem hb))
        intro hab
        have ha' := hcl ha
        have hb' := hcl hb
        have heq : (⟨a * b, hab⟩ : SLV K V) = ⟨a, ha'⟩ * ⟨b, hb'⟩ := Subtype.ext rfl
        rw [heq]; exact Subgroup.mul_mem _ (iha ha') (ihb hb')
      | inv a ha iha =>
        have hcl := (Subgroup.commutator_le.2 fun a ha b hb =>
          (SLV K V).mul_mem ((SLV K V).mul_mem ((SLV K V).mul_mem ha hb)
            ((SLV K V).inv_mem ha)) ((SLV K V).inv_mem hb))
        intro ha_inv
        have ha' := hcl ha
        have heq : (⟨a⁻¹, ha_inv⟩ : SLV K V) = (⟨a, ha'⟩ : SLV K V)⁻¹ := Subtype.ext rfl
        rw [heq]; exact Subgroup.inv_mem _ (iha ha')
    have him2 : fproj g ∈ (⁅(⊤ : Subgroup (PSL K V)), (⊤ : Subgroup (PSL K V))⁆) := by
      have : (⁅(⊤ : Subgroup (SLV K V)), (⊤ : Subgroup (SLV K V))⁆).map fproj ≤
          ⁅(⊤ : Subgroup (PSL K V)), (⊤ : Subgroup (PSL K V))⁆ := by
        rw [Subgroup.map_commutator]; exact Subgroup.commutator_mono le_top le_top
      exact this ⟨g, hg', rfl⟩
    exact him2
  let transvOf (u : V) (φ : Module.Dual K V) (hφ : φ u = 0) : PSL K V :=
    fproj ⟨(LinearEquiv.transvection hφ).toEquiv,
      transvections_subset_SLV K V ⟨φ, u, hφ, fun _ => rfl⟩⟩
  have htransv_mul : ∀ (u : V) (φ₁ φ₂ : Module.Dual K V) (h₁ : φ₁ u = 0) (h₂ : φ₂ u = 0),
      transvOf u φ₁ h₁ * transvOf u φ₂ h₂ =
        transvOf u (φ₁ + φ₂) (by simp [h₁, h₂]) := by
    intro u φ₁ φ₂ h₁ h₂
    apply Subtype.ext; apply Equiv.ext; intro p
    have hperm : ((LinearEquiv.transvection h₁).toEquiv * (LinearEquiv.transvection h₂).toEquiv) =
        (LinearEquiv.transvection (show (φ₁ + φ₂) u = 0 by simp [h₁, h₂])).toEquiv := by
      refine Equiv.ext fun z => ?_
      change (LinearEquiv.transvection h₁) ((LinearEquiv.transvection h₂) z) =
        (LinearEquiv.transvection (show (φ₁ + φ₂) u = 0 by simp [h₁, h₂])) z
      simp only [LinearEquiv.transvection.apply, LinearMap.add_apply, map_add, map_smul,
        smul_eq_mul, h₁, mul_zero, add_zero]
      module
    have hmul := map_mul fproj ⟨(LinearEquiv.transvection h₁).toEquiv,
        transvections_subset_SLV K V ⟨φ₁, u, h₁, fun _ => rfl⟩⟩
      ⟨(LinearEquiv.transvection h₂).toEquiv,
        transvections_subset_SLV K V ⟨φ₂, u, h₂, fun _ => rfl⟩⟩
    have hsub : (⟨(LinearEquiv.transvection h₁).toEquiv,
          transvections_subset_SLV K V ⟨φ₁, u, h₁, fun _ => rfl⟩⟩ *
        ⟨(LinearEquiv.transvection h₂).toEquiv,
          transvections_subset_SLV K V ⟨φ₂, u, h₂, fun _ => rfl⟩⟩ : SLV K V) =
        ⟨(LinearEquiv.transvection (show (φ₁ + φ₂) u = 0 by simp [h₁, h₂])).toEquiv,
          transvections_subset_SLV K V ⟨φ₁ + φ₂, u, by simp [h₁, h₂], fun _ => rfl⟩⟩ :=
      Subtype.ext hperm
    exact congrArg (fun q : PSL K V => q.1 p) (hmul.symm.trans (congrArg fproj hsub))
  let A : ℙ K V → Subgroup (PSL K V) := fun x =>
    { carrier := {π | ∃ (φ : Module.Dual K V) (hφ : φ x.rep = 0), π = transvOf x.rep φ hφ}
      one_mem' := ⟨0, rfl, by
        apply Subtype.ext; apply Equiv.ext; intro p
        have h1 : (LinearEquiv.transvection (rfl : (0 : Module.Dual K V) x.rep = 0)).toEquiv = 1 := by
          refine Equiv.ext fun z => ?_
          change z + (0 : K) • x.rep = z; simp
        have hs : (⟨(LinearEquiv.transvection (rfl : (0 : Module.Dual K V) x.rep = 0)).toEquiv,
            transvections_subset_SLV K V ⟨0, x.rep, rfl, fun _ => rfl⟩⟩ : SLV K V) = 1 :=
          Subtype.ext h1
        change (1 : Perm (ℙ K V)) p = (fproj _ : PSL K V).1 p
        rw [hs, map_one]; rfl⟩
      mul_mem' := by
        rintro _ _ ⟨φ₁, h₁, rfl⟩ ⟨φ₂, h₂, rfl⟩
        exact ⟨φ₁ + φ₂, by simp [h₁, h₂], htransv_mul x.rep φ₁ φ₂ h₁ h₂⟩
      inv_mem' := by
        rintro _ ⟨φ, hφ, rfl⟩
        refine ⟨-φ, by simp [hφ], ?_⟩
        apply inv_eq_of_mul_eq_one_right
        rw [htransv_mul]
        apply Subtype.ext; apply Equiv.ext; intro p
        have h1 : (LinearEquiv.transvection (show (φ + -φ) x.rep = 0 by simp [hφ])).toEquiv = 1 := by
          refine Equiv.ext fun z => ?_
          change z + (φ z + -φ z) • x.rep = z; simp
        have hs : (⟨(LinearEquiv.transvection (show (φ + -φ) x.rep = 0 by simp [hφ])).toEquiv,
            transvections_subset_SLV K V ⟨φ + -φ, x.rep, by simp [hφ], fun _ => rfl⟩⟩ : SLV K V) = 1 :=
          Subtype.ext h1
        change (fproj _ : PSL K V).1 p = (1 : Perm (ℙ K V)) p
        rw [hs, map_one]; rfl }
  have hA_le : ∀ x : ℙ K V, A x ≤ MulAction.stabilizer (PSL K V) x := by
    rintro x _ ⟨φ, hφ, rfl⟩
    change projPerm ⟨(LinearEquiv.transvection hφ).toEquiv,
      GLV_le_GammaL K V (SLV_le_GLV K V (transvections_subset_SLV K V ⟨φ, x.rep, hφ, fun _ => rfl⟩))⟩
      x = x
    have hne : (LinearEquiv.transvection hφ).toEquiv x.rep ≠ 0 := by
      change (LinearEquiv.transvection hφ) x.rep ≠ 0
      rw [LinearEquiv.transvection.apply, hφ, zero_smul, add_zero]
      exact x.rep_ne_zero
    conv_lhs => rhs; rw [← Projectivization.mk_rep x]
    rw [projPerm_mk _ _ _ hne]
    conv_rhs => rw [← Projectivization.mk_rep x]
    apply (Projectivization.mk_eq_mk_iff' K _ _ _ x.rep_ne_zero).2
    refine ⟨1, ?_⟩
    simp only [one_smul, LinearEquiv.coe_toEquiv, LinearEquiv.transvection.apply, hφ,
      zero_smul, add_zero]
  have hA_ab : ∀ x : ℙ K V, ∀ a b : A x, a * b = b * a := by
    rintro x ⟨_, φ₁, h₁, rfl⟩ ⟨_, φ₂, h₂, rfl⟩
    apply Subtype.ext
    change transvOf x.rep φ₁ h₁ * transvOf x.rep φ₂ h₂ =
      transvOf x.rep φ₂ h₂ * transvOf x.rep φ₁ h₁
    rw [htransv_mul, htransv_mul]
    simp only [add_comm]
  have hA_norm : ∀ (x : ℙ K V) (π : PSL K V) (a : PSL K V), a ∈ A x →
      π * a * π⁻¹ ∈ A (π • x) := by
    rintro x π _ ⟨φ, hφ, rfl⟩
    obtain ⟨g, rfl⟩ := hfproj_surj π
    obtain ⟨L, hL⟩ := SLV_le_GLV K V g.2
    have hg_eq : (g : Perm V) = L.toEquiv := hL.symm
    let y := fproj g • x
    have hLne : (g : Perm V) x.rep ≠ 0 :=
      fun h0 => x.rep_ne_zero (g.1.injective (h0.trans (GammaL_map_zero K V (GLV_le_GammaL K V (SLV_le_GLV K V g.2))).symm))
    have hLne' : L x.rep ≠ 0 := by simpa [hg_eq] using hLne
    have hLrep : Projectivization.mk K (L x.rep) hLne' = y := by
      change Projectivization.mk K (L x.rep) hLne' =
        projPerm ⟨g.1, GLV_le_GammaL K V (SLV_le_GLV K V g.2)⟩ x
      conv_rhs => rhs; rw [← Projectivization.mk_rep x]
      rw [projPerm_mk _ _ _ hLne]
      exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨1, by simp [hg_eq]⟩
    rw [← Projectivization.mk_rep y] at hLrep
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 hLrep
    have hc' : L x.rep = (c : K) • y.rep := by simpa [Units.smul_def] using hc.symm
    let φ' : Module.Dual K V := (c : K) • (φ.comp L.symm.toLinearMap)
    have hφ' : φ' y.rep = 0 := by
      change (c : K) * φ (L.symm y.rep) = 0
      have hly : L.symm y.rep = (c : K)⁻¹ • x.rep := by
        apply L.injective
        rw [LinearEquiv.apply_symm_apply, map_smul, hc', smul_smul, inv_mul_cancel₀ c.ne_zero,
          one_smul]
      rw [hly, map_smul, smul_eq_mul, hφ, mul_zero, mul_zero]
    refine ⟨φ', hφ', ?_⟩
    apply Subtype.ext; apply Equiv.ext; intro p
    have hconj : g.1 * (LinearEquiv.transvection hφ).toEquiv * g.1⁻¹ =
        (LinearEquiv.transvection hφ').toEquiv := by
      refine Equiv.ext fun z => ?_
      rw [Perm.mul_apply, Perm.mul_apply, hg_eq]
      have hginv : (L.toEquiv)⁻¹ z = L.symm z := rfl
      rw [hginv]
      change L ((LinearEquiv.transvection hφ) (L.symm z)) = (LinearEquiv.transvection hφ') z
      simp only [LinearEquiv.transvection.apply]
      change L (L.symm z + φ (L.symm z) • x.rep) = z + ((c : K) * φ (L.symm z)) • y.rep
      rw [map_add, LinearEquiv.apply_symm_apply, map_smul, hc', smul_smul, mul_comm]
    have hfg2 : fproj g * transvOf x.rep φ hφ * (fproj g)⁻¹ =
        fproj ⟨g.1 * (LinearEquiv.transvection hφ).toEquiv * g.1⁻¹,
          (SLV K V).mul_mem ((SLV K V).mul_mem g.2 (transvections_subset_SLV K V ⟨φ, x.rep, hφ, fun _ => rfl⟩))
            ((SLV K V).inv_mem g.2)⟩ := by
      rw [← map_inv fproj, ← map_mul, ← map_mul]
      rfl
    have hsub : (⟨g.1 * (LinearEquiv.transvection hφ).toEquiv * g.1⁻¹,
          (SLV K V).mul_mem ((SLV K V).mul_mem g.2 (transvections_subset_SLV K V ⟨φ, x.rep, hφ, fun _ => rfl⟩))
            ((SLV K V).inv_mem g.2)⟩ : SLV K V) =
        ⟨(LinearEquiv.transvection hφ').toEquiv,
          transvections_subset_SLV K V ⟨φ', y.rep, hφ', fun _ => rfl⟩⟩ :=
      Subtype.ext hconj
    exact congrArg (fun q : PSL K V => q.1 p) (hfg2.trans (congrArg fproj hsub))
  have hA_gen : Subgroup.closure (⋃ x : ℙ K V, (A x : Set (PSL K V))) = ⊤ := by
    refine le_antisymm le_top ?_
    rintro π -
    obtain ⟨g, rfl⟩ := hfproj_surj π
    have hg_cl : g.1 ∈ Subgroup.closure (transvections K V) := by
      rw [← SLV_eq_closure_transvections (by omega : 2 ≤ d)]; exact g.2
    suffices ∀ g0, g0 ∈ Subgroup.closure (transvections K V) → ∀ hg0 : g0 ∈ SLV K V,
        fproj ⟨g0, hg0⟩ ∈ Subgroup.closure (⋃ x : ℙ K V, (A x : Set (PSL K V))) from
      this g.1 hg_cl g.2
    intro g0 hg0
    induction hg0 using Subgroup.closure_induction with
    | mem t ht =>
      intro ht_SLV
      obtain ⟨φ, u, hφ, ht_eq⟩ := ht
      by_cases hu0 : u = 0
      · subst hu0
        have ht1 : t = 1 := Equiv.ext fun z => by rw [ht_eq, smul_zero, add_zero]; rfl
        have hgt1 : (⟨t, ht_SLV⟩ : SLV K V) = 1 := Subtype.ext ht1
        have hfe : fproj ⟨t, ht_SLV⟩ = 1 := by rw [hgt1, map_one]
        rw [hfe]; exact Subgroup.one_mem _
      · let x : ℙ K V := Projectivization.mk K u hu0
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ x.rep_ne_zero hu0).1
          (Projectivization.mk_rep x)
        let φ' : Module.Dual K V := (c : K)⁻¹ • φ
        have hφ' : φ' x.rep = 0 := by
          change (c : K)⁻¹ * φ x.rep = 0
          have hxrep : x.rep = (c : K) • u := by simpa [Units.smul_def] using hc.symm
          rw [hxrep, map_smul, smul_eq_mul, hφ, mul_zero, mul_zero]
        have hmem : fproj ⟨t, ht_SLV⟩ ∈ A x := by
          refine ⟨φ', hφ', ?_⟩
          apply Subtype.ext; apply Equiv.ext; intro p
          have hteq : t = (LinearEquiv.transvection hφ').toEquiv := by
            refine Equiv.ext fun z => ?_
            rw [ht_eq]
            change z + φ z • u = (LinearEquiv.transvection hφ') z
            rw [LinearEquiv.transvection.apply]
            have hxrep : x.rep = (c : K) • u := by simpa [Units.smul_def] using hc.symm
            change z + φ z • u = z + ((c : K)⁻¹ * φ z) • x.rep
            rw [hxrep, smul_smul, mul_assoc, mul_comm (φ z) (c : K), ← mul_assoc,
              inv_mul_cancel₀ c.ne_zero, one_mul]
          have hsub : (⟨t, ht_SLV⟩ : SLV K V) =
              ⟨(LinearEquiv.transvection hφ').toEquiv,
                transvections_subset_SLV K V ⟨φ', x.rep, hφ', fun _ => rfl⟩⟩ :=
            Subtype.ext hteq
          exact congrArg (fun q : PSL K V => q.1 p) (congrArg fproj hsub)
        exact Subgroup.subset_closure (Set.mem_iUnion.2 ⟨x, hmem⟩)
    | one =>
      intro h1
      have hgt1 : (⟨1, h1⟩ : SLV K V) = 1 := rfl
      rw [hgt1, map_one]; exact Subgroup.one_mem _
    | mul a b ha hb iha ihb =>
      have hcl := (@SLV_eq_closure_transvections K _ d (by omega : 2 ≤ d)).symm
      have ha' : a ∈ SLV K V := hcl ▸ ha
      have hb' : b ∈ SLV K V := hcl ▸ hb
      intro hab
      have hmul : fproj ⟨a * b, hab⟩ = fproj ⟨a, ha'⟩ * fproj ⟨b, hb'⟩ := by
        rw [← map_mul]; rfl
      rw [hmul]; exact Subgroup.mul_mem _ (iha ha') (ihb hb')
    | inv a ha iha =>
      have hcl := (@SLV_eq_closure_transvections K _ d (by omega : 2 ≤ d)).symm
      have ha' : a ∈ SLV K V := hcl ▸ ha
      intro ha_inv
      have hinv : fproj ⟨a⁻¹, ha_inv⟩ = (fproj ⟨a, ha'⟩)⁻¹ := by
        rw [← map_inv]; rfl
      rw [hinv]; exact Subgroup.inv_mem _ (iha ha')
  have hG_nt : Nontrivial (PSL K V) := by
    let i₀ : Fin d := ⟨0, by omega⟩
    let i₁ : Fin d := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
    let g := elemTransv K d h01 1
    have hg : g ∈ SLV K V := (elemTransvections_subset K d).trans (transvections_subset_SLV K V)
      ⟨i₀, i₁, h01, 1, rfl⟩
    let p₁ : ℙ K V := Projectivization.mk K (Pi.single i₁ (1 : K))
      (fun h0 => one_ne_zero (by
        have h1 := congrFun h0 i₁
        rw [Pi.zero_apply, Pi.single_eq_same] at h1
        exact h1))
    refine ⟨⟨fproj ⟨g, hg⟩, 1, fun heq => ?_⟩⟩
    have hp := congrArg (fun z : PSL K V => (z : Perm (ℙ K V)) p₁) heq
    change projPerm ⟨g, GLV_le_GammaL K V (SLV_le_GLV K V hg)⟩ p₁ = p₁ at hp
    have hg_eval : g (Pi.single i₁ (1 : K)) = Pi.single i₁ (1 : K) + Pi.single i₀ (1 : K) := by
      rw [elemTransv_apply]
      simp [i₁]
    have hg_ne : g (Pi.single i₁ (1 : K)) ≠ 0 := fun h0 => one_ne_zero (by
      have h1 := congrFun (h0 ▸ hg_eval) i₁
      rw [Pi.add_apply, Pi.zero_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01.symm, add_zero] at h1
      exact h1.symm)
    rw [projPerm_mk _ _ _ hg_ne] at hp
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 hp
    have hc0 := congrFun hc i₀
    rw [Units.smul_def, Pi.smul_apply, hg_eval] at hc0
    simp [i₀, i₁, h01, h01.symm] at hc0
  exact iwasawa_isSimpleGroup hprim hfaith hperf A hA_le hA_ab hA_norm hA_gen hG_nt

/-- `PSp_d(K)` is simple for `6 ≤ d` (`B` alternating nondegenerate). -/
theorem PSp_isSimpleGroup {K : Type*} [Field K] [Fintype K] {d : ℕ} (hd : 6 ≤ d)
    {B : LinearMap.BilinForm K (Fin d → K)} (hBa : B.IsAlt) (hBn : B.Nondegenerate) :
    IsSimpleGroup (PSp K (Fin d → K) B) := by
  classical
  let V := Fin d → K
  let _ : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  have hPSp_eq : PSp K V B = ((Sp K V B).subgroupOf (GammaL K V)).map (projHom K V) :=
    projImage_eq_map (K := K) (V := V) (Sp K V B) ((Sp_le_GLV K V B).trans (GLV_le_GammaL K V)) _
  let fproj : Sp K V B →* PSp K V B :=
    ((projHom K V).comp (Subgroup.inclusion ((Sp_le_GLV K V B).trans (GLV_le_GammaL K V)))).codRestrict
      (PSp K V B) fun x => by
        rw [hPSp_eq]
        exact ⟨⟨x.1, GLV_le_GammaL K V (Sp_le_GLV K V B x.2)⟩, x.2, rfl⟩
  have hfproj_surj : Function.Surjective fproj := by
    rintro ⟨π, hπ⟩
    rw [hPSp_eq] at hπ
    obtain ⟨⟨g, hg⟩, hgS, rfl⟩ := hπ
    exact ⟨⟨g, hgS⟩, rfl⟩
  let tr (u : V) (c : K) : Sp K V B := ⟨sympTransv B hBa u c, sympTransv_mem_Sp B hBa u c⟩
  have htr_mul : ∀ u : V, ∀ c₁ c₂ : K, tr u c₁ * tr u c₂ = tr u (c₁ + c₂) := fun u c₁ c₂ => by
    apply Subtype.ext; apply Equiv.ext; intro x
    change sympTransv B hBa u c₁ (sympTransv B hBa u c₂ x) = sympTransv B hBa u (c₁ + c₂) x
    simp only [sympTransv, Equiv.coe_fn_mk, map_add, LinearMap.BilinForm.smul_right,
      hBa u, mul_zero, add_zero]
    module
  have htr_mv : ∀ u v : V, B u v ≠ 0 →
      (tr (u - v) (-(B u v)⁻¹) : Perm V) u = v := by
    intro u v huv
    change u + (-(B u v)⁻¹ * B (u - v) u) • (u - v) = v
    have hbu : B (u - v) u = -B v u := by simp [map_sub, hBa u]
    have hbv : B v u = -B u v := bilin_alt_skew hBa v u
    rw [hbu, hbv, neg_neg, neg_mul, inv_mul_cancel₀ huv, neg_one_smul]
    abel
  have htr_fix : ∀ z e : V, ∀ c : K, B e z = 0 → (tr z c : Perm V) e = e := by
    intro z e c hez
    change e + (c * B z e) • z = e
    rw [bilin_alt_skew hBa z e, hez, neg_zero, mul_zero, zero_smul, add_zero]
  have htr_mv_inv : ∀ u v : V, B u v ≠ 0 →
      (tr (u - v) (-(B u v)⁻¹) : Perm V)⁻¹ v = u := by
    intro u v huv
    rw [Perm.inv_eq_iff_eq]
    exact (htr_mv u v huv).symm
  have hSp_trans : ∀ u v : V, u ≠ 0 → v ≠ 0 → ∃ g : Sp K V B, (g : Perm V) u = v := by
    intro u v hu hv
    by_cases huv : B u v ≠ 0
    · exact ⟨tr (u - v) (-(B u v)⁻¹), htr_mv u v huv⟩
    · push Not at huv
      obtain ⟨w₁, hw₁⟩ : ∃ w₁ : V, B u w₁ ≠ 0 := by
        by_contra h0; push Not at h0; exact hu (hBn.1 u h0)
      by_cases hvw1 : B v w₁ ≠ 0
      · have hw1v : B w₁ v ≠ 0 := by rw [bilin_alt_skew hBa]; exact neg_ne_zero.2 hvw1
        exact ⟨tr (w₁ - v) (-(B w₁ v)⁻¹) * tr (u - w₁) (-(B u w₁)⁻¹), by
          rw [Subgroup.coe_mul, Perm.mul_apply, htr_mv u w₁ hw₁, htr_mv w₁ v hw1v]⟩
      · push Not at hvw1
        obtain ⟨w₂, hw₂⟩ : ∃ w₂ : V, B v w₂ ≠ 0 := by
          by_contra h0; push Not at h0; exact hv (hBn.1 v h0)
        by_cases huw2 : B u w₂ ≠ 0
        · have hw2v : B w₂ v ≠ 0 := by rw [bilin_alt_skew hBa]; exact neg_ne_zero.2 hw₂
          exact ⟨tr (w₂ - v) (-(B w₂ v)⁻¹) * tr (u - w₂) (-(B u w₂)⁻¹), by
            rw [Subgroup.coe_mul, Perm.mul_apply, htr_mv u w₂ huw2, htr_mv w₂ v hw2v]⟩
        · push Not at huw2
          let w := w₁ + w₂
          have huw : B u w ≠ 0 := by simp [w, map_add, huw2, hw₁]
          have hvw : B v w ≠ 0 := by simp [w, map_add, hvw1, hw₂]
          have hwv : B w v ≠ 0 := by rw [bilin_alt_skew hBa]; exact neg_ne_zero.2 hvw
          exact ⟨tr (w - v) (-(B w v)⁻¹) * tr (u - w) (-(B u w)⁻¹), by
            rw [Subgroup.coe_mul, Perm.mul_apply, htr_mv u w huw, htr_mv w v hwv]⟩
  have hStab_trans_ne : ∀ e f₁ f₂ : V, B e f₁ ≠ 0 → B e f₂ ≠ 0 →
      ∃ g : Sp K V B, (g : Perm V) e = e ∧ ∃ c : Kˣ, (g : Perm V) f₁ = (c : K) • f₂ := by
    intro e f₁ f₂ hf₁ hf₂
    let f₁' := (B e f₁)⁻¹ • f₁
    let f₂' := (B e f₂)⁻¹ • f₂
    have hef1 : B e f₁' = 1 := by simp [f₁', inv_mul_cancel₀ hf₁]
    have hef2 : B e f₂' = 1 := by simp [f₂', inv_mul_cancel₀ hf₂]
    have hmv : ∃ g : Sp K V B, (g : Perm V) e = e ∧ (g : Perm V) f₁' = f₂' := by
      by_cases hff : B f₁' f₂' ≠ 0
      · refine ⟨tr (f₁' - f₂') (-(B f₁' f₂')⁻¹), htr_fix _ _ _ ?_, htr_mv f₁' f₂' hff⟩
        simp [map_sub, hef1, hef2]
      · push Not at hff
        let f₃ := f₁' + e
        have hf3_1 : B f₁' f₃ = -1 := by
          simp only [f₃, map_add, hBa f₁', zero_add]
          rw [bilin_alt_skew hBa f₁' e, hef1]
        have hf3_2 : B f₃ f₂' = 1 := by
          simp only [f₃, map_add, LinearMap.add_apply, hff, zero_add, hef2]
        have hf13_e : B e (f₁' - f₃) = 0 := by
          simp [f₃, map_sub, map_add, hef1, hBa e]
        have hf32_e : B e (f₃ - f₂') = 0 := by
          simp [f₃, map_sub, map_add, hef1, hef2, hBa e]
        refine ⟨tr (f₃ - f₂') (-(B f₃ f₂')⁻¹) * tr (f₁' - f₃) (-(B f₁' f₃)⁻¹), ?_, ?_⟩
        · have h1 : (tr (f₁' - f₃) (-(B f₁' f₃)⁻¹) : Perm V) e = e := htr_fix _ _ _ hf13_e
          have h2 : (tr (f₃ - f₂') (-(B f₃ f₂')⁻¹) : Perm V) e = e := htr_fix _ _ _ hf32_e
          rw [Subgroup.coe_mul, Perm.mul_apply, h1, h2]
        · rw [Subgroup.coe_mul, Perm.mul_apply, htr_mv f₁' f₃ (by rw [hf3_1]; exact neg_ne_zero.2 one_ne_zero),
            htr_mv f₃ f₂' (by rw [hf3_2]; exact one_ne_zero)]
    obtain ⟨g, hge, hgf⟩ := hmv
    refine ⟨g, hge, Units.mk0 (B e f₁) hf₁ * (Units.mk0 (B e f₂) hf₂)⁻¹, ?_⟩
    obtain ⟨L, _, hL⟩ := g.2
    have hg_eq : (g : Perm V) = L.toEquiv := hL.symm
    have h1 : f₁ = B e f₁ • f₁' := by simp [f₁', smul_smul, mul_inv_cancel₀ hf₁]
    have h2 : f₂' = (B e f₂)⁻¹ • f₂ := rfl
    calc (g : Perm V) f₁ = L (B e f₁ • f₁') := by rw [hg_eq, ← h1]; rfl
      _ = B e f₁ • L f₁' := map_smul L _ _
      _ = B e f₁ • f₂' := by rw [show L f₁' = (g : Perm V) f₁' from by rw [hg_eq]; rfl, hgf]
      _ = (Units.mk0 (B e f₁) hf₁ * (Units.mk0 (B e f₂) hf₂)⁻¹ : Kˣ) • f₂ := by
          rw [Units.smul_def, Units.val_mul, Units.val_inv_eq_inv_val,
            Units.val_mk0, Units.val_mk0, h2, smul_smul]
  have hStab_trans_eq : ∀ e w₁ w₂ : V, e ≠ 0 → B e w₁ = 0 → B e w₂ = 0 →
      (∀ c : K, w₁ ≠ c • e) → (∀ c : K, w₂ ≠ c • e) →
      ∃ g : Sp K V B, (g : Perm V) e = e ∧ (g : Perm V) w₁ = w₂ := by
    intro e w₁ w₂ he hw₁e hw₂e hw₁_ne hw₂_ne
    by_cases hww : B w₁ w₂ ≠ 0
    · refine ⟨tr (w₁ - w₂) (-(B w₁ w₂)⁻¹), htr_fix _ _ _ ?_, htr_mv w₁ w₂ hww⟩
      simp [map_sub, hw₁e, hw₂e]
    · push Not at hww
      have hker_not : ∀ w : V, (∀ c : K, w ≠ c • e) → ∃ z : V, B e z = 0 ∧ B w z ≠ 0 := by
        intro w hw
        by_contra h0
        push Not at h0
        obtain ⟨f₀, hf₀⟩ : ∃ f₀ : V, B e f₀ ≠ 0 := by
          by_contra h1; push Not at h1; exact he (hBn.1 e h1)
        let f := (B e f₀)⁻¹ • f₀
        have hef : B e f = 1 := by simp [f, inv_mul_cancel₀ hf₀]
        have hwf : w = B w f • e := sub_eq_zero.1 (hBn.1 (w - B w f • e) fun x => by
          have hx_ker : B e (x - B e x • f) = 0 := by
            simp [map_sub, LinearMap.BilinForm.smul_right, hef]
          have hw_zero := h0 (x - B e x • f) hx_ker
          simp only [map_sub, LinearMap.BilinForm.smul_right] at hw_zero
          rw [map_sub, LinearMap.sub_apply, LinearMap.BilinForm.smul_left]
          rw [sub_eq_zero] at hw_zero
          rw [hw_zero]
          ring)
        exact hw (B w f) hwf
      obtain ⟨z₁, hz₁e, hz₁⟩ := hker_not w₁ hw₁_ne
      by_cases hw2z1 : B w₂ z₁ ≠ 0
      · have hz12 : B z₁ w₂ ≠ 0 := by rw [bilin_alt_skew hBa]; exact neg_ne_zero.2 hw2z1
        refine ⟨tr (z₁ - w₂) (-(B z₁ w₂)⁻¹) * tr (w₁ - z₁) (-(B w₁ z₁)⁻¹), ?_, ?_⟩
        · have h1 : (tr (w₁ - z₁) (-(B w₁ z₁)⁻¹) : Perm V) e = e :=
            htr_fix _ _ _ (by simp [map_sub, hw₁e, hz₁e])
          have h2 : (tr (z₁ - w₂) (-(B z₁ w₂)⁻¹) : Perm V) e = e :=
            htr_fix _ _ _ (by simp [map_sub, hz₁e, hw₂e])
          rw [Subgroup.coe_mul, Perm.mul_apply, h1, h2]
        · rw [Subgroup.coe_mul, Perm.mul_apply, htr_mv w₁ z₁ hz₁, htr_mv z₁ w₂ hz12]
      · push Not at hw2z1
        obtain ⟨z₂, hz₂e, hz₂⟩ := hker_not w₂ hw₂_ne
        by_cases hw1z2 : B w₁ z₂ ≠ 0
        · have hz22 : B z₂ w₂ ≠ 0 := by rw [bilin_alt_skew hBa]; exact neg_ne_zero.2 hz₂
          refine ⟨tr (z₂ - w₂) (-(B z₂ w₂)⁻¹) * tr (w₁ - z₂) (-(B w₁ z₂)⁻¹), ?_, ?_⟩
          · have h1 : (tr (w₁ - z₂) (-(B w₁ z₂)⁻¹) : Perm V) e = e :=
              htr_fix _ _ _ (by simp [map_sub, hw₁e, hz₂e])
            have h2 : (tr (z₂ - w₂) (-(B z₂ w₂)⁻¹) : Perm V) e = e :=
              htr_fix _ _ _ (by simp [map_sub, hz₂e, hw₂e])
            rw [Subgroup.coe_mul, Perm.mul_apply, h1, h2]
          · rw [Subgroup.coe_mul, Perm.mul_apply, htr_mv w₁ z₂ hw1z2, htr_mv z₂ w₂ hz22]
        · push Not at hw1z2
          let z := z₁ + z₂
          have hze : B e z = 0 := by simp [z, map_add, hz₁e, hz₂e]
          have hw1z : B w₁ z ≠ 0 := by simp [z, map_add, hw1z2, hz₁]
          have hw2z : B w₂ z ≠ 0 := by simp [z, map_add, hw2z1, hz₂]
          have hzw2 : B z w₂ ≠ 0 := by rw [bilin_alt_skew hBa]; exact neg_ne_zero.2 hw2z
          refine ⟨tr (z - w₂) (-(B z w₂)⁻¹) * tr (w₁ - z) (-(B w₁ z)⁻¹), ?_, ?_⟩
          · have h1 : (tr (w₁ - z) (-(B w₁ z)⁻¹) : Perm V) e = e :=
              htr_fix _ _ _ (by simp [map_sub, hw₁e, hze])
            have h2 : (tr (z - w₂) (-(B z w₂)⁻¹) : Perm V) e = e :=
              htr_fix _ _ _ (by simp [map_sub, hze, hw₂e])
            rw [Subgroup.coe_mul, Perm.mul_apply, h1, h2]
          · rw [Subgroup.coe_mul, Perm.mul_apply, htr_mv w₁ z hw1z, htr_mv z w₂ hzw2]
  have htrans : MulAction.IsPretransitive (PSp K V B) (ℙ K V) := ⟨fun x y => by
    obtain ⟨g, hg⟩ := hSp_trans x.rep y.rep x.rep_ne_zero y.rep_ne_zero
    have hg_ne : g.1 x.rep ≠ 0 := by rw [hg]; exact y.rep_ne_zero
    refine ⟨fproj g, ?_⟩
    change projPerm ⟨g.1, GLV_le_GammaL K V (Sp_le_GLV K V B g.2)⟩ x = y
    rw [← Projectivization.mk_rep x, ← Projectivization.mk_rep y, projPerm_mk _ _ _ hg_ne]
    exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨1, by simpa using hg.symm⟩⟩
  have hprim : IsPreprimitive (PSp K V B) (ℙ K V) := ⟨fun {S} hS => by
    by_cases hsub : (S : Set (ℙ K V)).Subsingleton
    · exact Or.inl hsub
    · refine Or.inr ?_
      rw [Set.not_subsingleton_iff] at hsub
      obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hsub
      have hcase_ne : ∀ a b : ℙ K V, a ∈ S → b ∈ S → B a.rep b.rep ≠ 0 → S = Set.univ := by
        intro a b ha hb hab
        rw [Set.eq_univ_iff_forall]
        intro y
        by_cases hya : y = a
        · subst hya; exact ha
        · by_cases hyb_ne : B a.rep y.rep ≠ 0
          · obtain ⟨g, hga, c, hgy⟩ := hStab_trans_ne a.rep b.rep y.rep hab hyb_ne
            have hg_ne_a : g.1 a.rep ≠ 0 := by rw [hga]; exact a.rep_ne_zero
            have hg_ne_b : g.1 b.rep ≠ 0 := by rw [hgy]; exact smul_ne_zero c.ne_zero y.rep_ne_zero
            have hga_pt : (fproj g : PSp K V B) • a = a := by
              change projPerm ⟨g.1, GLV_le_GammaL K V (Sp_le_GLV K V B g.2)⟩ a = a
              rw [← Projectivization.mk_rep a, projPerm_mk _ _ _ hg_ne_a]
              exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨1, by simpa using hga.symm⟩
            have hgb_pt : (fproj g : PSp K V B) • b = y := by
              change projPerm ⟨g.1, GLV_le_GammaL K V (Sp_le_GLV K V B g.2)⟩ b = y
              rw [← Projectivization.mk_rep b, ← Projectivization.mk_rep y, projPerm_mk _ _ _ hg_ne_b]
              exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨c, by simpa [Units.smul_def] using hgy.symm⟩
            have hmem : ((fproj g : PSp K V B) • S ∩ (1 : PSp K V B) • S).Nonempty :=
              ⟨a, Set.mem_smul_set.2 ⟨a, ha, hga_pt⟩, by rw [one_smul]; exact ha⟩
            have hsmul := (MulAction.isBlock_iff_smul_eq_smul_of_nonempty.1 hS) hmem
            rw [one_smul] at hsmul
            have hym : y ∈ (fproj g : PSp K V B) • S := Set.mem_smul_set.2 ⟨b, hb, hgb_pt⟩
            rwa [hsmul] at hym
          · push Not at hyb_ne
            have hy_not_a : ∀ c : K, y.rep ≠ c • a.rep := fun c hc => hya (by
              rw [← Projectivization.mk_rep y, ← Projectivization.mk_rep a]
              exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨c, hc.symm⟩)
            obtain ⟨f₁, hf₁⟩ : ∃ f₁ : V, B a.rep f₁ ≠ 0 := by
              by_contra h0; push Not at h0; exact a.rep_ne_zero (hBn.1 a.rep h0)
            obtain ⟨f₂, hf₂⟩ : ∃ f₂ : V, B y.rep f₂ ≠ 0 := by
              by_contra h0; push Not at h0; exact y.rep_ne_zero (hBn.1 y.rep h0)
            obtain ⟨f, haf, hyf⟩ : ∃ f : V, B a.rep f ≠ 0 ∧ B y.rep f ≠ 0 := by
              by_cases h1 : B y.rep f₁ ≠ 0
              · exact ⟨f₁, hf₁, h1⟩
              · by_cases h2 : B a.rep f₂ ≠ 0
                · exact ⟨f₂, h2, hf₂⟩
                · push Not at h1 h2
                  exact ⟨f₁ + f₂, by simpa [map_add, h2] using hf₁, by simpa [map_add, h1] using hf₂⟩
            have hf0 : f ≠ 0 := fun h0 => haf (by rw [h0, map_zero])
            let pf : ℙ K V := Projectivization.mk K f hf0
            have hpf_mem : pf ∈ S := by
              obtain ⟨g, hga, c, hgb⟩ := hStab_trans_ne a.rep b.rep f hab haf
              have hg_ne_a : g.1 a.rep ≠ 0 := by rw [hga]; exact a.rep_ne_zero
              have hg_ne_b : g.1 b.rep ≠ 0 := by rw [hgb]; exact smul_ne_zero c.ne_zero hf0
              have hga_pt : (fproj g : PSp K V B) • a = a := by
                change projPerm ⟨g.1, GLV_le_GammaL K V (Sp_le_GLV K V B g.2)⟩ a = a
                rw [← Projectivization.mk_rep a, projPerm_mk _ _ _ hg_ne_a]
                exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨1, by simpa using hga.symm⟩
              have hgb_pt : (fproj g : PSp K V B) • b = pf := by
                change projPerm ⟨g.1, GLV_le_GammaL K V (Sp_le_GLV K V B g.2)⟩ b = pf
                rw [← Projectivization.mk_rep b, projPerm_mk _ _ _ hg_ne_b]
                exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨c, by simpa [Units.smul_def] using hgb.symm⟩
              have hmem : ((fproj g : PSp K V B) • S ∩ (1 : PSp K V B) • S).Nonempty :=
                ⟨a, Set.mem_smul_set.2 ⟨a, ha, hga_pt⟩, by rw [one_smul]; exact ha⟩
              have hsmul := (MulAction.isBlock_iff_smul_eq_smul_of_nonempty.1 hS) hmem
              rw [one_smul] at hsmul
              have hpfm : pf ∈ (fproj g : PSp K V B) • S := Set.mem_smul_set.2 ⟨b, hb, hgb_pt⟩
              rwa [hsmul] at hpfm
            obtain ⟨c₀, hc₀⟩ := (Projectivization.mk_eq_mk_iff K _ _ pf.rep_ne_zero hf0).1
              (Projectivization.mk_rep pf)
            have hpf_rep : pf.rep = (c₀ : K) • f := by simpa [Units.smul_def] using hc₀.symm
            have hfa_rep : B pf.rep a.rep ≠ 0 := by
              rw [hpf_rep, LinearMap.BilinForm.smul_left, bilin_alt_skew hBa f a.rep]
              exact mul_ne_zero c₀.ne_zero (neg_ne_zero.2 haf)
            have hfy_rep : B pf.rep y.rep ≠ 0 := by
              rw [hpf_rep, LinearMap.BilinForm.smul_left, bilin_alt_skew hBa f y.rep]
              exact mul_ne_zero c₀.ne_zero (neg_ne_zero.2 hyf)
            obtain ⟨g, hgf, c, hga⟩ := hStab_trans_ne pf.rep a.rep y.rep hfa_rep hfy_rep
            have hg_ne_pf : g.1 pf.rep ≠ 0 := by rw [hgf]; exact pf.rep_ne_zero
            have hg_ne_a : g.1 a.rep ≠ 0 := by rw [hga]; exact smul_ne_zero c.ne_zero y.rep_ne_zero
            have hgf_pt : (fproj g : PSp K V B) • pf = pf := by
              change projPerm ⟨g.1, GLV_le_GammaL K V (Sp_le_GLV K V B g.2)⟩ pf = pf
              rw [← Projectivization.mk_rep pf, projPerm_mk _ _ _ hg_ne_pf]
              exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨1, by simpa using hgf.symm⟩
            have hga_pt : (fproj g : PSp K V B) • a = y := by
              change projPerm ⟨g.1, GLV_le_GammaL K V (Sp_le_GLV K V B g.2)⟩ a = y
              rw [← Projectivization.mk_rep a, ← Projectivization.mk_rep y, projPerm_mk _ _ _ hg_ne_a]
              exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨c, by simpa [Units.smul_def] using hga.symm⟩
            have hmem : ((fproj g : PSp K V B) • S ∩ (1 : PSp K V B) • S).Nonempty :=
              ⟨pf, Set.mem_smul_set.2 ⟨pf, hpf_mem, hgf_pt⟩, by rw [one_smul]; exact hpf_mem⟩
            have hsmul := (MulAction.isBlock_iff_smul_eq_smul_of_nonempty.1 hS) hmem
            rw [one_smul] at hsmul
            have hym : y ∈ (fproj g : PSp K V B) • S := Set.mem_smul_set.2 ⟨a, ha, hga_pt⟩
            rwa [hsmul] at hym
      by_cases h12 : B x₁.rep x₂.rep ≠ 0
      · exact hcase_ne x₁ x₂ hx₁ hx₂ h12
      ·
          push Not at h12
          have hx2_not_x1 : ∀ c : K, x₂.rep ≠ c • x₁.rep := fun c hc => hne.symm (by
            rw [← Projectivization.mk_rep x₂, ← Projectivization.mk_rep x₁]
            exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨c, hc.symm⟩)
          obtain ⟨f₀, hf₀⟩ : ∃ f₀ : V, B x₁.rep f₀ ≠ 0 := by
            by_contra h0; push Not at h0; exact x₁.rep_ne_zero (hBn.1 x₁.rep h0)
          let W := LinearMap.ker (B x₁.rep) ⊓ LinearMap.ker (B f₀)
          have hW_fin : 4 ≤ Module.finrank K W := by
            let φ : V →ₗ[K] (K × K) :=
              { toFun := fun v => (B x₁.rep v, B f₀ v)
                map_add' := fun a b => by simp [map_add]
                map_smul' := fun r a => by simp [map_smul] }
            have hrk := LinearMap.finrank_range_add_finrank_ker φ
            have hle : Module.finrank K (LinearMap.range φ) ≤ 2 := by
              calc Module.finrank K (LinearMap.range φ) ≤ Module.finrank K (K × K) := Submodule.finrank_le _
                _ = 2 := by simp [Module.finrank_prod]
            have hker : LinearMap.ker φ = W := by
              ext v; simp [φ, W, Submodule.mem_inf, LinearMap.mem_ker, Prod.ext_iff]
            have hker_fin : Module.finrank K W = Module.finrank K (LinearMap.ker φ) := by rw [hker]
            rw [Module.finrank_fin_fun] at hrk
            omega
          have hW_nd : ∀ w : W, (∀ y : W, B w.1 y.1 = 0) → w = 0 := by
            intro w hw
            apply Subtype.ext
            refine hBn.1 w.1 fun z => ?_
            let f₁ := (B x₁.rep f₀)⁻¹ • f₀
            have hxf1 : B x₁.rep f₁ = 1 := by simp [f₁, LinearMap.BilinForm.smul_right, inv_mul_cancel₀ hf₀]
            have hf1x : B f₁ x₁.rep = -1 := by rw [bilin_alt_skew hBa, hxf1]
            let zW : V := z - (-B f₁ z) • x₁.rep - (B x₁.rep z) • f₁
            have hzW : zW ∈ W := by
              refine ⟨?_, ?_⟩
              · change B x₁.rep zW = 0
                simp [zW, map_sub, LinearMap.BilinForm.smul_right, hBa x₁.rep, hxf1]
              · change B f₀ zW = 0
                have hfx : B f₀ x₁.rep = -B x₁.rep f₀ := bilin_alt_skew hBa f₀ x₁.rep
                have hff : B f₀ f₁ = 0 := by simp [f₁, LinearMap.BilinForm.smul_right, hBa f₀]
                simp only [zW, f₁, map_sub, LinearMap.BilinForm.smul_right,
                  LinearMap.BilinForm.smul_left, hfx, hff, mul_zero, sub_zero]
                rw [mul_neg, neg_mul, neg_neg, mul_comm (B x₁.rep f₀)⁻¹, mul_assoc,
                  inv_mul_cancel₀ hf₀, mul_one, sub_self]
            have hwzW : B w.1 zW = 0 := hw ⟨zW, hzW⟩
            have hwx1 : B w.1 x₁.rep = 0 := by
              rw [bilin_alt_skew hBa, w.2.1, neg_zero]
            have hwf1 : B w.1 f₁ = 0 := by
              simp only [f₁, LinearMap.BilinForm.smul_right]
              rw [bilin_alt_skew hBa w.1 f₀, w.2.2, neg_zero, mul_zero]
            simp only [zW, map_sub, LinearMap.BilinForm.smul_right, hwx1, hwf1, mul_zero,
              sub_zero] at hwzW
            exact hwzW
          have hW_nt : Nontrivial W := by rw [← Module.finrank_pos_iff (R := K)]; omega
          obtain ⟨e₂, he₂0⟩ := exists_ne (0 : W)
          obtain ⟨f₂, hf₂⟩ : ∃ f₂ : W, B e₂.1 f₂.1 ≠ 0 := by
            by_contra h0; push Not at h0; exact he₂0 (hW_nd e₂ h0)
          have he2_not_x1 : ∀ c : K, e₂.1 ≠ c • x₁.rep := fun c hc => by
            have := congrArg (fun v => B v f₂.1) hc
            rw [LinearMap.BilinForm.smul_left, f₂.2.1, mul_zero] at this
            exact hf₂ this
          have hf2_not_x1 : ∀ c : K, f₂.1 ≠ c • x₁.rep := fun c hc => by
            have := congrArg (fun v => B e₂.1 v) hc
            rw [LinearMap.BilinForm.smul_right, bilin_alt_skew hBa e₂.1 x₁.rep, e₂.2.1,
              neg_zero, mul_zero] at this
            exact hf₂ this
          obtain ⟨g₁, hgx1, hge2⟩ := hStab_trans_eq x₁.rep x₂.rep e₂.1 x₁.rep_ne_zero h12
            e₂.2.1 hx2_not_x1 he2_not_x1
          obtain ⟨g₂, hgx1', hgf2⟩ := hStab_trans_eq x₁.rep x₂.rep f₂.1 x₁.rep_ne_zero h12
            f₂.2.1 hx2_not_x1 hf2_not_x1
          have hf20 : f₂.1 ≠ 0 := fun h0 => hf₂ (by rw [h0, map_zero])
          have he20' : e₂.1 ≠ 0 := fun h0 => he₂0 (Subtype.ext h0)
          let pe₂ : ℙ K V := Projectivization.mk K e₂.1 he20'
          let pf₂ : ℙ K V := Projectivization.mk K f₂.1 hf20
          have hpe2 : pe₂ ∈ S := by
            have hg1_ne1 : g₁.1 x₁.rep ≠ 0 := by rw [hgx1]; exact x₁.rep_ne_zero
            have hg1_ne2 : g₁.1 x₂.rep ≠ 0 := by rw [hge2]; exact he20'
            have hgx : (fproj g₁ : PSp K V B) • x₁ = x₁ := by
              change projPerm ⟨g₁.1, GLV_le_GammaL K V (Sp_le_GLV K V B g₁.2)⟩ x₁ = x₁
              rw [← Projectivization.mk_rep x₁, projPerm_mk _ _ _ hg1_ne1]
              exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨1, by simpa using hgx1.symm⟩
            have hgy : (fproj g₁ : PSp K V B) • x₂ = pe₂ := by
              change projPerm ⟨g₁.1, GLV_le_GammaL K V (Sp_le_GLV K V B g₁.2)⟩ x₂ = pe₂
              rw [← Projectivization.mk_rep x₂, projPerm_mk _ _ _ hg1_ne2]
              exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨1, by simpa using hge2.symm⟩
            have hmem : ((fproj g₁ : PSp K V B) • S ∩ (1 : PSp K V B) • S).Nonempty :=
              ⟨x₁, Set.mem_smul_set.2 ⟨x₁, hx₁, hgx⟩, by rw [one_smul]; exact hx₁⟩
            have hsmul := (MulAction.isBlock_iff_smul_eq_smul_of_nonempty.1 hS) hmem
            rw [one_smul] at hsmul
            have hpm : pe₂ ∈ (fproj g₁ : PSp K V B) • S := Set.mem_smul_set.2 ⟨x₂, hx₂, hgy⟩
            rwa [hsmul] at hpm
          have hpf2 : pf₂ ∈ S := by
            have hg2_ne1 : g₂.1 x₁.rep ≠ 0 := by rw [hgx1']; exact x₁.rep_ne_zero
            have hg2_ne2 : g₂.1 x₂.rep ≠ 0 := by rw [hgf2]; exact hf20
            have hgx : (fproj g₂ : PSp K V B) • x₁ = x₁ := by
              change projPerm ⟨g₂.1, GLV_le_GammaL K V (Sp_le_GLV K V B g₂.2)⟩ x₁ = x₁
              rw [← Projectivization.mk_rep x₁, projPerm_mk _ _ _ hg2_ne1]
              exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨1, by simpa using hgx1'.symm⟩
            have hgy : (fproj g₂ : PSp K V B) • x₂ = pf₂ := by
              change projPerm ⟨g₂.1, GLV_le_GammaL K V (Sp_le_GLV K V B g₂.2)⟩ x₂ = pf₂
              rw [← Projectivization.mk_rep x₂, projPerm_mk _ _ _ hg2_ne2]
              exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨1, by simpa using hgf2.symm⟩
            have hmem : ((fproj g₂ : PSp K V B) • S ∩ (1 : PSp K V B) • S).Nonempty :=
              ⟨x₁, Set.mem_smul_set.2 ⟨x₁, hx₁, hgx⟩, by rw [one_smul]; exact hx₁⟩
            have hsmul := (MulAction.isBlock_iff_smul_eq_smul_of_nonempty.1 hS) hmem
            rw [one_smul] at hsmul
            have hpm : pf₂ ∈ (fproj g₂ : PSp K V B) • S := Set.mem_smul_set.2 ⟨x₂, hx₂, hgy⟩
            rwa [hsmul] at hpm
          obtain ⟨c₁, hc₁⟩ := (Projectivization.mk_eq_mk_iff K _ _ pe₂.rep_ne_zero he20').1
            (Projectivization.mk_rep pe₂)
          obtain ⟨c₂, hc₂⟩ := (Projectivization.mk_eq_mk_iff K _ _ pf₂.rep_ne_zero hf20).1
            (Projectivization.mk_rep pf₂)
          have hne_rep : B pe₂.rep pf₂.rep ≠ 0 := by
            have h1 : pe₂.rep = (c₁ : K) • e₂.1 := by simpa [Units.smul_def] using hc₁.symm
            have h2 : pf₂.rep = (c₂ : K) • f₂.1 := by simpa [Units.smul_def] using hc₂.symm
            rw [h1, h2, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
            exact mul_ne_zero c₁.ne_zero (mul_ne_zero c₂.ne_zero hf₂)
          exact hcase_ne pe₂ pf₂ hpe2 hpf2 hne_rep⟩
  have hfaith : FaithfulSMul (PSp K V B) (ℙ K V) :=
    ⟨fun h => Subtype.ext (Equiv.ext h)⟩
  have hperf : ⁅(⊤ : Subgroup (PSp K V B)), (⊤ : Subgroup (PSp K V B))⁆ = ⊤ := by
    refine le_antisymm le_top ?_
    rintro π -
    obtain ⟨g, rfl⟩ := hfproj_surj π
    have hg : g.1 ∈ ⁅Sp K V B, Sp K V B⁆ := by
      rw [commutator_Sp_eq_self (by rw [Module.finrank_fin_fun]; exact hd) B hBa hBn]
      exact g.2
    have hg' : g ∈ ⁅(⊤ : Subgroup (Sp K V B)), (⊤ : Subgroup (Sp K V B))⁆ := by
      let g0 : Perm V := g.1
      have hg0 : g0 ∈ ⁅Sp K V B, Sp K V B⁆ := hg
      suffices ∀ x, x ∈ ⁅Sp K V B, Sp K V B⁆ → ∀ hx : x ∈ Sp K V B,
          (⟨x, hx⟩ : Sp K V B) ∈ ⁅(⊤ : Subgroup (Sp K V B)), (⊤ : Subgroup (Sp K V B))⁆ from
        this g0 hg0 g.2
      intro x hx
      induction hx using Subgroup.closure_induction with
      | mem y hy =>
        obtain ⟨a, ha, b, hb, rfl⟩ := hy
        intro hab
        have heq : (⟨⁅a, b⁆, hab⟩ : Sp K V B) = ⁅(⟨a, ha⟩ : Sp K V B), ⟨b, hb⟩⁆ := by
          apply Subtype.ext; simp [commutatorElement_def]
        rw [heq]
        exact Subgroup.commutator_mem_commutator trivial trivial
      | one => intro h1; exact Subgroup.one_mem _
      | mul a b ha hb iha ihb =>
        have hcl := subgroup_commutator_self_le (Sp K V B)
        intro hab
        have ha' := hcl ha
        have hb' := hcl hb
        have heq : (⟨a * b, hab⟩ : Sp K V B) = ⟨a, ha'⟩ * ⟨b, hb'⟩ := Subtype.ext rfl
        rw [heq]; exact Subgroup.mul_mem _ (iha ha') (ihb hb')
      | inv a ha iha =>
        have hcl := subgroup_commutator_self_le (Sp K V B)
        intro ha_inv
        have ha' := hcl ha
        have heq : (⟨a⁻¹, ha_inv⟩ : Sp K V B) = (⟨a, ha'⟩ : Sp K V B)⁻¹ := Subtype.ext rfl
        rw [heq]; exact Subgroup.inv_mem _ (iha ha')
    have him2 : fproj g ∈ ⁅(⊤ : Subgroup (PSp K V B)), (⊤ : Subgroup (PSp K V B))⁆ := by
      have : (⁅(⊤ : Subgroup (Sp K V B)), (⊤ : Subgroup (Sp K V B))⁆).map fproj ≤
          ⁅(⊤ : Subgroup (PSp K V B)), (⊤ : Subgroup (PSp K V B))⁆ := by
        rw [Subgroup.map_commutator]; exact Subgroup.commutator_mono le_top le_top
      exact this ⟨g, hg', rfl⟩
    exact him2
  let A : ℙ K V → Subgroup (PSp K V B) := fun x =>
    { carrier := {π | ∃ c : K, π = fproj (tr x.rep c)}
      one_mem' := ⟨0, by
        apply Subtype.ext; apply Equiv.ext; intro p
        have h1 : tr x.rep 0 = 1 := Subtype.ext (Equiv.ext fun z => by simp [tr, sympTransv])
        change (1 : Perm (ℙ K V)) p = (fproj (tr x.rep 0) : PSp K V B).1 p
        rw [h1, map_one]; rfl⟩
      mul_mem' := by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        exact ⟨c₁ + c₂, by rw [← map_mul, htr_mul]⟩
      inv_mem' := by
        rintro _ ⟨c, rfl⟩
        refine ⟨-c, by
          apply inv_eq_of_mul_eq_one_right
          rw [← map_mul, htr_mul, add_neg_cancel]
          have h1 : tr x.rep 0 = 1 := Subtype.ext (Equiv.ext fun z => by simp [tr, sympTransv])
          rw [h1, map_one]⟩ }
  have hA_le : ∀ x : ℙ K V, A x ≤ MulAction.stabilizer (PSp K V B) x := by
    rintro x _ ⟨c, rfl⟩
    change projPerm ⟨(tr x.rep c).1, GLV_le_GammaL K V (Sp_le_GLV K V B (tr x.rep c).2)⟩ x = x
    have htr_fix_x : (tr x.rep c).1 x.rep = x.rep := by
      change x.rep + (c * B x.rep x.rep) • x.rep = x.rep
      rw [hBa x.rep, mul_zero, zero_smul, add_zero]
    have hne : (tr x.rep c).1 x.rep ≠ 0 := by rw [htr_fix_x]; exact x.rep_ne_zero
    conv_lhs => rhs; rw [← Projectivization.mk_rep x]
    rw [projPerm_mk _ _ _ hne]
    conv_rhs => rw [← Projectivization.mk_rep x]
    apply (Projectivization.mk_eq_mk_iff' K _ _ _ x.rep_ne_zero).2
    refine ⟨1, ?_⟩
    simp only [one_smul, htr_fix_x]
  have hA_ab : ∀ x : ℙ K V, ∀ a b : A x, a * b = b * a := by
    rintro x ⟨_, c₁, rfl⟩ ⟨_, c₂, rfl⟩
    apply Subtype.ext
    change fproj (tr x.rep c₁) * fproj (tr x.rep c₂) =
      fproj (tr x.rep c₂) * fproj (tr x.rep c₁)
    rw [← map_mul, ← map_mul, htr_mul, htr_mul, add_comm]
  have hA_norm : ∀ (x : ℙ K V) (π : PSp K V B) (a : PSp K V B), a ∈ A x →
      π * a * π⁻¹ ∈ A (π • x) := by
    rintro x π _ ⟨c, rfl⟩
    obtain ⟨g, rfl⟩ := hfproj_surj π
    obtain ⟨L, hB_L, hL_eq⟩ := g.2
    let y := fproj g • x
    have hg_ne : (g : Perm V) x.rep ≠ 0 := fun h0 => x.rep_ne_zero (g.1.injective (h0.trans
      (GammaL_map_zero K V (GLV_le_GammaL K V (Sp_le_GLV K V B g.2))).symm))
    have hL_ne : L x.rep ≠ 0 := by
      have : (g : Perm V) x.rep = L x.rep := by rw [← hL_eq]; rfl
      rwa [← this]
    have hLrep : Projectivization.mk K (L x.rep) hL_ne = y := by
      change Projectivization.mk K (L x.rep) hL_ne =
        projPerm ⟨g.1, GLV_le_GammaL K V (Sp_le_GLV K V B g.2)⟩ x
      conv_rhs => rhs; rw [← Projectivization.mk_rep x]
      rw [projPerm_mk _ _ _ hg_ne]
      exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨1, by simp [← hL_eq]; rfl⟩
    rw [← Projectivization.mk_rep y] at hLrep
    obtain ⟨α, hα⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 hLrep
    have hLy : L x.rep = (α : K) • y.rep := by
      simpa [Units.smul_def] using hα.symm
    refine ⟨((α : K) * (α : K)) * c, ?_⟩
    have hconj : g * tr x.rep c * g⁻¹ = tr y.rep (((α : K) * (α : K)) * c) := by
      apply Subtype.ext; refine Equiv.ext fun z => ?_
      have hg_eq : (g : Perm V) = L.toEquiv := hL_eq.symm
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Perm.mul_apply, Perm.mul_apply,
        hg_eq]
      have hginv : (L.toEquiv)⁻¹ z = L.symm z := rfl
      rw [hginv]
      change L (L.symm z + (c * B x.rep (L.symm z)) • x.rep) =
        z + (((α : K) * (α : K)) * c * B y.rep z) • y.rep
      have hB_inv : B x.rep (L.symm z) = B (L x.rep) z := by
        have h := hB_L x.rep (L.symm z)
        rw [LinearEquiv.apply_symm_apply] at h
        exact h.symm
      rw [map_add, LinearEquiv.apply_symm_apply, map_smul, hB_inv, hLy,
        LinearMap.BilinForm.smul_left, smul_smul]
      ring_nf
    rw [← map_inv fproj, ← map_mul, ← map_mul, hconj]
  have hA_gen : Subgroup.closure (⋃ x : ℙ K V, (A x : Set (PSp K V B))) = ⊤ := by
    refine le_antisymm le_top ?_
    rintro π -
    obtain ⟨g, rfl⟩ := hfproj_surj π
    have hg_cl : g.1 ∈ Subgroup.closure
        {h | ∃ (u : V) (c : K), ∀ x, h x = x + (c * B u x) • u} := by
      rw [← Sp_eq_closure_symplecticTransvections_proved B hBa hBn]
      exact g.2
    suffices ∀ g0, g0 ∈ Subgroup.closure
        {h | ∃ (u : V) (c : K), ∀ x, h x = x + (c * B u x) • u} → ∀ hg0 : g0 ∈ Sp K V B,
        fproj ⟨g0, hg0⟩ ∈ Subgroup.closure (⋃ x : ℙ K V, (A x : Set (PSp K V B))) from
      this g.1 hg_cl g.2
    intro g0 hg0
    induction hg0 using Subgroup.closure_induction with
    | mem t ht =>
      intro ht_Sp
      obtain ⟨u, c, ht_eq⟩ := ht
      by_cases hu0 : u = 0
      · subst hu0
        have ht1 : t = 1 := Equiv.ext fun z => by rw [ht_eq, smul_zero, add_zero]; rfl
        have hgt1 : (⟨t, ht_Sp⟩ : Sp K V B) = 1 := Subtype.ext ht1
        have hfe : fproj ⟨t, ht_Sp⟩ = 1 := by rw [hgt1, map_one]
        rw [hfe]; exact Subgroup.one_mem _
      · let x : ℙ K V := Projectivization.mk K u hu0
        obtain ⟨α, hα⟩ := (Projectivization.mk_eq_mk_iff K _ _ x.rep_ne_zero hu0).1
          (Projectivization.mk_rep x)
        have hxrep : u = (α : K)⁻¹ • x.rep := by
          have hα' : x.rep = (α : K) • u := by simpa [Units.smul_def] using hα.symm
          rw [hα', smul_smul, inv_mul_cancel₀ α.ne_zero, one_smul]
        have hmem : fproj ⟨t, ht_Sp⟩ ∈ A x := by
          refine ⟨((α : K)⁻¹ * (α : K)⁻¹) * c, ?_⟩
          have hsub : (⟨t, ht_Sp⟩ : Sp K V B) = tr x.rep (((α : K)⁻¹ * (α : K)⁻¹) * c) := by
            apply Subtype.ext; apply Equiv.ext; intro z
            rw [ht_eq]
            change z + (c * B u z) • u =
              z + (((α : K)⁻¹ * (α : K)⁻¹) * c * B x.rep z) • x.rep
            rw [hxrep, LinearMap.BilinForm.smul_left, smul_smul]
            ring_nf
          rw [hsub]
        exact Subgroup.subset_closure (Set.mem_iUnion.2 ⟨x, hmem⟩)
    | one =>
      intro h1
      have hgt1 : (⟨1, h1⟩ : Sp K V B) = 1 := rfl
      rw [hgt1, map_one]; exact Subgroup.one_mem _
    | mul a b ha hb iha ihb =>
      have hcl := (Sp_eq_closure_symplecticTransvections_proved B hBa hBn).symm
      have ha' : a ∈ Sp K V B := hcl ▸ ha
      have hb' : b ∈ Sp K V B := hcl ▸ hb
      intro hab
      have hmul : fproj ⟨a * b, hab⟩ = fproj ⟨a, ha'⟩ * fproj ⟨b, hb'⟩ := by
        rw [← map_mul]; rfl
      rw [hmul]; exact Subgroup.mul_mem _ (iha ha') (ihb hb')
    | inv a ha iha =>
      have hcl := (Sp_eq_closure_symplecticTransvections_proved B hBa hBn).symm
      have ha' : a ∈ Sp K V B := hcl ▸ ha
      intro ha_inv
      have hinv : fproj ⟨a⁻¹, ha_inv⟩ = (fproj ⟨a, ha'⟩)⁻¹ := by
        rw [← map_inv]; rfl
      rw [hinv]; exact Subgroup.inv_mem _ (iha ha')
  have hG_nt : Nontrivial (PSp K V B) := by
    obtain ⟨e, he0⟩ := exists_ne (0 : V)
    obtain ⟨f, hf⟩ : ∃ f : V, B e f ≠ 0 := by
      by_contra h0; push Not at h0; exact he0 (hBn.1 e h0)
    have hf0 : f ≠ 0 := fun h0 => hf (by rw [h0, map_zero])
    let pf : ℙ K V := Projectivization.mk K f hf0
    refine ⟨⟨fproj (tr e 1), 1, fun heq => ?_⟩⟩
    have hp := congrArg (fun z : PSp K V B => (z : Perm (ℙ K V)) pf) heq
    change projPerm ⟨(tr e 1).1, GLV_le_GammaL K V (Sp_le_GLV K V B (tr e 1).2)⟩ pf = pf at hp
    have hte : (tr e 1 : Perm V) f = f + B e f • e := by
      change f + (1 * B e f) • e = f + B e f • e; simp
    have hte_ne : (tr e 1 : Perm V) f ≠ 0 := fun h0 => by
      have hf' := congrArg (fun v => B e v) (h0 ▸ hte)
      rw [map_add, LinearMap.BilinForm.smul_right, hBa e, mul_zero, add_zero, map_zero] at hf'
      exact hf hf'.symm
    rw [projPerm_mk _ _ _ hte_ne] at hp
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 hp
    rw [hte, Units.smul_def] at hc
    have hc_mul := congrArg (fun v => B e v) hc
    simp only [map_add, LinearMap.BilinForm.smul_right, hBa e, mul_zero, add_zero] at hc_mul
    have hc1 : (c : K) = 1 := mul_right_cancel₀ hf (by simpa using hc_mul)
    rw [hc1, one_smul] at hc
    have hzero : B e f • e = 0 := by simpa using sub_eq_zero.2 hc.symm
    rcases smul_eq_zero.1 hzero with h1 | h2
    · exact hf h1
    · exact he0 h2
  exact iwasawa_isSimpleGroup hprim hfaith hperf A hA_le hA_ab hA_norm hA_gen hG_nt

end SimpleClassical

/-! ### Part 3: Proof of `F-HA'` (`fha_prime_of_aschbacher`) from `Aschbacher1984` and `Liebeck1985ClassS` -/

section FHACert

open scoped commutatorElement Pointwise

private def addEquiv_to_zmodLinearEquiv {p : ℕ} [Fact p.Prime] {U V : Type*}
    [AddCommGroup U] [Module (ZMod p) U] [AddCommGroup V] [Module (ZMod p) V]
    (e : U ≃+ V) : U ≃ₗ[ZMod p] V where
  toFun := e
  invFun := e.symm
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_add' := e.map_add
  map_smul' c x := by
    change e (c • x) = c • e x
    rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    exact e.toAddMonoidHom.map_nsmul c.val x

private lemma exists_dual_ne_zero {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    [Module.Finite K A] {u : A} (hu : u ≠ 0) : ∃ φ : Module.Dual K A, φ u ≠ 0 := by
  let b := Module.finBasis K A
  have hrep : b.repr u ≠ 0 := fun h => hu (b.repr.injective (h.trans (b.repr.map_zero).symm))
  have hne : ∃ i, b.repr u i ≠ 0 := by
    by_contra h0; push Not at h0; exact hrep (Finsupp.ext h0)
  obtain ⟨i, hi⟩ := hne
  exact ⟨b.coord i, hi⟩

private def tensorEval {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (φ : Module.Dual K A) (ψ : Module.Dual K B) :
    TensorProduct K A B →ₗ[K] K :=
  (TensorProduct.lid K K).toLinearMap.comp (TensorProduct.map φ ψ)

@[simp] private lemma tensorEval_tmul {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (φ : Module.Dual K A) (ψ : Module.Dual K B) (u : A) (w : B) :
    tensorEval φ ψ (u ⊗ₜ[K] w) = φ u * ψ w := by
  simp [tensorEval]

private lemma tmul_ne_zero_of_ne_zero {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [Module.Finite K A] [Module.Finite K B]
    {u : A} {w : B} (hu : u ≠ 0) (hw : w ≠ 0) : u ⊗ₜ[K] w ≠ 0 := by
  obtain ⟨φ, hφ⟩ := exists_dual_ne_zero (K := K) hu
  obtain ⟨ψ, hψ⟩ := exists_dual_ne_zero (K := K) hw
  intro h0
  have hev := congrArg (tensorEval φ ψ) h0
  rw [tensorEval_tmul, map_zero] at hev
  exact mul_ne_zero hφ hψ hev

private def tensorLeftSlice {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (ψ : Module.Dual K B) : TensorProduct K A B →ₗ[K] A :=
  (TensorProduct.rid K A).toLinearMap.comp (TensorProduct.map LinearMap.id ψ)

@[simp] private lemma tensorLeftSlice_tmul {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (ψ : Module.Dual K B) (u : A) (w : B) :
    tensorLeftSlice ψ (u ⊗ₜ[K] w) = ψ w • u := by
  simp [tensorLeftSlice]

private def tensorRightSlice {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (φ : Module.Dual K A) : TensorProduct K A B →ₗ[K] B :=
  (TensorProduct.lid K B).toLinearMap.comp (TensorProduct.map φ LinearMap.id)

@[simp] private lemma tensorRightSlice_tmul {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (φ : Module.Dual K A) (u : A) (w : B) :
    tensorRightSlice φ (u ⊗ₜ[K] w) = φ u • w := by
  simp [tensorRightSlice]

private def rTensorFinOneEquiv (K A : Type*) [Field K] [AddCommGroup A] [Module K A] :
    TensorProduct K A (Fin 1 → K) ≃ₗ[K] A :=
  LinearEquiv.ofLinearMap
    (tensorLeftSlice (LinearMap.proj (0 : Fin 1)))
    ((TensorProduct.mk K A (Fin 1 → K)).flip (fun _ => 1))
    (LinearMap.ext fun u => by simp)
    (TensorProduct.ext' fun u w => by
      have hw : w = w 0 • (fun _ : Fin 1 => (1 : K)) :=
        funext fun i => by rw [Fin.eq_zero i]; simp
      conv_rhs => rw [hw]
      simp [TensorProduct.smul_tmul])

private lemma card_PGammaL_finOne {K : Type*} [Field K] :
    Nat.card (PGammaL K (Fin 1 → K)) = 1 := by
  have hsub : Subsingleton (ℙ K (Fin 1 → K)) := ⟨fun x y => by
    obtain ⟨c, hc⟩ : ∃ c : K, x.rep = c • y.rep := by
      have hy0 : y.rep 0 ≠ 0 := fun h => y.rep_ne_zero (funext fun i => by rw [Fin.eq_zero i]; exact h)
      refine ⟨x.rep 0 / y.rep 0, funext fun i => ?_⟩
      rw [Fin.eq_zero i, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hy0]
    have hc0 : c ≠ 0 := by
      rintro rfl; rw [zero_smul] at hc; exact x.rep_ne_zero hc
    rw [← Projectivization.mk_rep x, ← Projectivization.mk_rep y]
    exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨Units.mk0 c hc0, hc.symm⟩⟩
  let _ : Subsingleton (Perm (ℙ K (Fin 1 → K))) := ⟨fun a b => Equiv.ext fun p => Subsingleton.elim _ _⟩
  let _ : Subsingleton (PGammaL K (Fin 1 → K)) := inferInstance
  exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨1⟩⟩

private lemma normal_GammaSp_Sp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) : ((Sp K V B).subgroupOf (GammaSp K V B)).Normal := by
  refine ⟨fun ⟨x, hx⟩ hxSp ⟨g, hg⟩ => ?_⟩
  change g * x * g⁻¹ ∈ Sp K V B
  obtain ⟨L, hBL, rfl⟩ := hxSp
  obtain ⟨σ, c, hc, ha, hs, hb⟩ := hg
  have hg_inv_add : ∀ u v, g⁻¹ (u + v) = g⁻¹ u + g⁻¹ v := fun u v => g.injective (by simp [ha])
  have hg_inv_smul : ∀ (a : K) u, g⁻¹ (a • u) = σ.symm a • g⁻¹ u := fun a u => g.injective (by simp [hs])
  have hg_inv_B : ∀ u v, B (g⁻¹ u) (g⁻¹ v) = σ.symm c⁻¹ * σ.symm (B u v) := fun u v => by
    have h := hb (g⁻¹ u) (g⁻¹ v)
    simp only [perm_apply_inv_self] at h
    rw [h, map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc,
      map_one, one_mul]
  let L' : V ≃ₗ[K] V :=
    { toEquiv := g * L.toEquiv * g⁻¹
      map_add' := fun u v => by
        change g (L (g⁻¹ (u + v))) = g (L (g⁻¹ u)) + g (L (g⁻¹ v))
        rw [hg_inv_add, map_add, ha]
      map_smul' := fun a u => by
        change g (L (g⁻¹ (a • u))) = a • g (L (g⁻¹ u))
        rw [hg_inv_smul, map_smul, hs, RingEquiv.apply_symm_apply] }
  refine ⟨L', fun u v => ?_, rfl⟩
  change B (g (L (g⁻¹ u))) (g (L (g⁻¹ v))) = B u v
  rw [hb, hBL, hg_inv_B, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
    ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

private lemma normal_GammaUV_SUV {K : Type*} [Field K] {d : ℕ} (hd : 2 ≤ d)
    (B : (Fin d → K) → (Fin d → K) → K) :
    ((SUV K (Fin d → K) B).subgroupOf (GammaUV K (Fin d → K) B)).Normal := by
  refine ⟨fun ⟨x, hx⟩ hxSU ⟨g, hg⟩ => ?_⟩
  change g * x * g⁻¹ ∈ SUV K (Fin d → K) B
  have hxG : x ∈ GUV K (Fin d → K) B := hxSU.1
  have hxSL : x ∈ SLV K (Fin d → K) := hxSU.2
  refine ⟨?_, ?_⟩
  · obtain ⟨L, rfl, hBL⟩ := hxG
    obtain ⟨hg1, σ, c, hc, hs, hb⟩ := hg
    obtain ⟨_, ha, _⟩ := hg1
    have hg_inv_add : ∀ u v, g⁻¹ (u + v) = g⁻¹ u + g⁻¹ v := fun u v => g.injective (by simp [ha])
    have hg_inv_smul : ∀ (a : K) u, g⁻¹ (a • u) = σ.symm a • g⁻¹ u := fun a u => g.injective (by simp [hs])
    have hg_inv_B : ∀ u v, B (g⁻¹ u) (g⁻¹ v) = σ.symm c⁻¹ * σ.symm (B u v) := fun u v => by
      have h := hb (g⁻¹ u) (g⁻¹ v)
      simp only [perm_apply_inv_self] at h
      rw [h, map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc,
        map_one, one_mul]
    let L' : (Fin d → K) ≃ₗ[K] (Fin d → K) :=
      { toEquiv := g * L.toEquiv * g⁻¹
        map_add' := fun u v => by
          change g (L (g⁻¹ (u + v))) = g (L (g⁻¹ u)) + g (L (g⁻¹ v))
          rw [hg_inv_add, map_add, ha]
        map_smul' := fun a u => by
          change g (L (g⁻¹ (a • u))) = a • g (L (g⁻¹ u))
          rw [hg_inv_smul, map_smul, hs, RingEquiv.apply_symm_apply] }
    refine ⟨L', rfl, fun u v => ?_⟩
    change B (g (L (g⁻¹ u))) (g (L (g⁻¹ v))) = B u v
    rw [hb, hBL, hg_inv_B, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
      ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  · have hnorm := SLV_normal_GammaL (K := K) (d := d) hd
    have hmem := hnorm.conj_mem ⟨x, GLV_le_GammaL K _ (SLV_le_GLV K _ hxSL)⟩ hxSL ⟨g, hg.1⟩
    simpa [Subgroup.mem_subgroupOf] using hmem

lemma GOV_le_GammaOV {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) : GOV K V Q ≤ GammaOV K V Q := by
  rintro g ⟨L, rfl, hQL⟩
  exact ⟨GLV_le_GammaL K V ⟨L, rfl⟩, RingEquiv.refl K, 1, one_ne_zero,
    fun a x => L.map_smul a x, fun x => by simpa using hQL x⟩

private lemma normal_GammaOV_OmegaV {K : Type*} [Field K] {d : ℕ} (hd : 2 ≤ d)
    (Q : QuadraticForm K (Fin d → K)) :
    ((OmegaV K (Fin d → K) Q).subgroupOf (GammaOV K (Fin d → K) Q)).Normal := by
  have hSOV_norm : ((SOV K (Fin d → K) Q).subgroupOf (GammaOV K (Fin d → K) Q)).Normal := by
    refine ⟨fun ⟨x, hx⟩ hxSO ⟨g, hg⟩ => ?_⟩
    change g * x * g⁻¹ ∈ SOV K (Fin d → K) Q
    refine ⟨?_, ?_⟩
    · obtain ⟨L, rfl, hQL⟩ := hxSO.1
      obtain ⟨hg1, σ, c, hc, hs, hq⟩ := hg
      obtain ⟨_, ha, _⟩ := hg1
      have hg_inv_add : ∀ u v, g⁻¹ (u + v) = g⁻¹ u + g⁻¹ v := fun u v => g.injective (by simp [ha])
      have hg_inv_smul : ∀ (a : K) u, g⁻¹ (a • u) = σ.symm a • g⁻¹ u := fun a u => g.injective (by simp [hs])
      have hg_inv_Q : ∀ u, Q (g⁻¹ u) = σ.symm c⁻¹ * σ.symm (Q u) := fun u => by
        have h := hq (g⁻¹ u)
        simp only [perm_apply_inv_self] at h
        rw [h, map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc,
          map_one, one_mul]
      let L' : (Fin d → K) ≃ₗ[K] (Fin d → K) :=
        { toEquiv := g * L.toEquiv * g⁻¹
          map_add' := fun u v => by
            change g (L (g⁻¹ (u + v))) = g (L (g⁻¹ u)) + g (L (g⁻¹ v))
            rw [hg_inv_add, map_add, ha]
          map_smul' := fun a u => by
            change g (L (g⁻¹ (a • u))) = a • g (L (g⁻¹ u))
            rw [hg_inv_smul, map_smul, hs, RingEquiv.apply_symm_apply] }
      refine ⟨L', rfl, fun u => ?_⟩
      change Q (g (L (g⁻¹ u))) = Q u
      rw [hq, hQL, hg_inv_Q, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
        ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    · have hnorm := SLV_normal_GammaL (K := K) (d := d) hd
      have hmem := hnorm.conj_mem ⟨x, GLV_le_GammaL K _ (SLV_le_GLV K _ hxSO.2)⟩ hxSO.2 ⟨g, hg.1⟩
      simpa [Subgroup.mem_subgroupOf] using hmem
  refine ⟨fun ⟨x, hx⟩ hxOm ⟨g, hg⟩ => ?_⟩
  change g * x * g⁻¹ ∈ OmegaV K (Fin d → K) Q
  have hx' : x ∈ ⁅SOV K (Fin d → K) Q, SOV K (Fin d → K) Q⁆ := hxOm
  have hconj : ∀ y, y ∈ ⁅SOV K (Fin d → K) Q, SOV K (Fin d → K) Q⁆ →
      g * y * g⁻¹ ∈ ⁅SOV K (Fin d → K) Q, SOV K (Fin d → K) Q⁆ := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hz
      have hca : g * a * g⁻¹ ∈ SOV K (Fin d → K) Q :=
        hSOV_norm.conj_mem ⟨a, GOV_le_GammaOV Q ha.1⟩ ha ⟨g, hg⟩
      have hcb : g * b * g⁻¹ ∈ SOV K (Fin d → K) Q :=
        hSOV_norm.conj_mem ⟨b, GOV_le_GammaOV Q hb.1⟩ hb ⟨g, hg⟩
      have hceq : g * ⁅a, b⁆ * g⁻¹ = ⁅g * a * g⁻¹, g * b * g⁻¹⁆ := by
        simp only [commutatorElement_def]; group
      rw [hceq]
      exact Subgroup.subset_closure ⟨_, hca, _, hcb, rfl⟩
    | one => simp [(OmegaV K (Fin d → K) Q).one_mem]
    | mul a b _ _ ha hb =>
      have hmeq : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
      rw [hmeq]; exact (OmegaV K (Fin d → K) Q).mul_mem ha hb
    | inv a _ ha =>
      have hieq : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
      rw [hieq]; exact (OmegaV K (Fin d → K) Q).inv_mem ha
  exact hconj x hx'

lemma card_units_galoisField_eq (p f : ℕ) [Fact p.Prime] (hf : 1 ≤ f) :
    Nat.card (GaloisField p f)ˣ = p ^ f - 1 := by
  classical
  letI : Fintype (GaloisField p f) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card,
    GaloisField.card p f (by omega)]

private lemma card_SLV_mul_le_GammaL {p f d : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd : 1 ≤ d) :
    Nat.card (GammaL (GaloisField p f) (Fin d → GaloisField p f)) ≤
      f * (p ^ f - 1) * Nat.card (SLV (GaloisField p f) (Fin d → GaloisField p f)) := by
  let K := GaloisField p f
  let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Finite (K ≃+* K) := Finite.of_injective _ DFunLike.coe_injective
  let _ : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, hd⟩)⟩⟩
  have h1 : Nat.card (GammaL K V) = Nat.card (gammaSigma K V).range * Nat.card (GLV K V) := by
    have hkm := Subgroup.card_eq_card_quotient_mul_card_subgroup (gammaSigma K V).ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange (gammaSigma K V)).toEquiv] at hkm
    have hker : Nat.card (gammaSigma K V).ker = Nat.card (GLV K V) := by
      refine Nat.card_congr (Equiv.ofBijective
        (fun x => ⟨x.1.1, (mem_ker_gammaSigma x.1).1 x.2⟩) ⟨?_, ?_⟩)
      · intro a b h; exact Subtype.ext (Subtype.ext (congrArg (fun z : GLV K V => (z : Perm V)) h))
      · rintro ⟨g, hg⟩
        exact ⟨⟨⟨g, GLV_le_GammaL K V hg⟩, (mem_ker_gammaSigma ⟨g, GLV_le_GammaL K V hg⟩).2 hg⟩, rfl⟩
    rwa [hker] at hkm
  have hrange : Nat.card (gammaSigma K V).range ≤ f := by
    have hle := Nat.card_le_card_of_injective _ (gammaSigma K V).range.subtype_injective
    rwa [card_ringAut_galoisField p (by omega : f ≠ 0)] at hle
  let detHom : GLV K V →* Kˣ :=
    { toFun := fun g => LinearEquiv.det (Classical.choose g.2)
      map_one' := by
        have h := Classical.choose_spec (GLV K V).one_mem
        have hid : Classical.choose (GLV K V).one_mem = LinearEquiv.refl K V :=
          LinearEquiv.toEquiv_injective (Equiv.ext fun x => congrArg (fun p : Perm V => p x) h)
        rw [hid, LinearEquiv.det_refl]
      map_mul' := fun g₁ g₂ => by
        have h12 := Classical.choose_spec (g₁ * g₂).2
        have h1 := Classical.choose_spec g₁.2
        have h2 := Classical.choose_spec g₂.2
        have heq : Classical.choose (g₁ * g₂).2 =
            (Classical.choose g₂.2).trans (Classical.choose g₁.2) :=
          LinearEquiv.toEquiv_injective (Equiv.ext fun x => by
            have ha : (Classical.choose (g₁ * g₂).2) x = (g₁ * g₂).1 x :=
              congrArg (fun p : Perm V => p x) h12
            have hb : (Classical.choose g₂.2) x = g₂.1 x :=
              congrArg (fun p : Perm V => p x) h2
            have hc : (Classical.choose g₁.2) ((Classical.choose g₂.2) x) =
                g₁.1 ((Classical.choose g₂.2) x) :=
              congrArg (fun p : Perm V => p ((Classical.choose g₂.2) x)) h1
            change (Classical.choose (g₁ * g₂).2) x = (Classical.choose g₁.2) ((Classical.choose g₂.2) x)
            rw [ha, Subgroup.coe_mul, Perm.mul_apply, ← hb]
            exact hc.symm)
        rw [heq, LinearEquiv.det_trans] }
  have hgl : Nat.card (GLV K V) ≤ (p ^ f - 1) * Nat.card (SLV K V) := by
    have hkm := Subgroup.card_eq_card_quotient_mul_card_subgroup detHom.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange detHom).toEquiv] at hkm
    have hr : Nat.card detHom.range ≤ p ^ f - 1 := by
      have hle := Nat.card_le_card_of_injective _ detHom.range.subtype_injective
      rwa [card_units_galoisField_eq p f hf] at hle
    have hk : Nat.card detHom.ker = Nat.card (SLV K V) := by
      refine Nat.card_congr (Equiv.ofBijective
        (fun x => ⟨x.1.1, by
          refine ⟨Classical.choose x.1.2, ?_, Classical.choose_spec x.1.2⟩
          exact x.2⟩) ⟨?_, ?_⟩)
      · intro a b h; exact Subtype.ext (Subtype.ext (congrArg (fun z : SLV K V => (z : Perm V)) h))
      · rintro ⟨g, L, hdet, hgL⟩
        have hgGL : g ∈ GLV K V := ⟨L, hgL⟩
        have hL_eq : Classical.choose hgGL = L :=
          LinearEquiv.toEquiv_injective ((Classical.choose_spec hgGL).trans hgL.symm)
        refine ⟨⟨⟨g, hgGL⟩, ?_⟩, rfl⟩
        change LinearEquiv.det (Classical.choose hgGL) = 1
        rwa [hL_eq]
    rw [hkm, hk]
    exact Nat.mul_le_mul_right _ hr
  calc Nat.card (GammaL K V) = Nat.card (gammaSigma K V).range * Nat.card (GLV K V) := h1
    _ ≤ f * ((p ^ f - 1) * Nat.card (SLV K V)) := Nat.mul_le_mul hrange hgl
    _ = f * (p ^ f - 1) * Nat.card (SLV K V) := (mul_assoc _ _ _).symm

private lemma card_le_mul_of_witness {V : Type*} (G₀ N₀ : Subgroup (Perm V))
    (hNG : N₀ ≤ G₀) {α : Type*} [Finite α] (φ : G₀ → α)
    (hfiber : ∀ g₁ g₂ : G₀, φ g₁ = φ g₂ → (g₁⁻¹ * g₂ : G₀).1 ∈ N₀) :
    Nat.card G₀ ≤ Nat.card α * Nat.card N₀ := by
  classical
  have hkm := Subgroup.card_eq_card_quotient_mul_card_subgroup (N₀.subgroupOf G₀)
  have hN : Nat.card (N₀.subgroupOf G₀) = Nat.card N₀ := by
    refine Nat.card_congr (Equiv.ofBijective (fun x => ⟨x.1.1, x.2⟩)
      ⟨fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z : N₀ => (z : Perm V)) h)),
       fun ⟨x, hx⟩ => ⟨⟨⟨x, hNG hx⟩, hx⟩, rfl⟩⟩)
  have hq : Nat.card (G₀ ⧸ (N₀.subgroupOf G₀)) ≤ Nat.card α := by
    refine Nat.card_le_card_of_injective (fun q => φ (Quotient.out q)) ?_
    intro q₁ q₂ h
    have hr : (Quotient.out q₁)⁻¹ * Quotient.out q₂ ∈ N₀.subgroupOf G₀ :=
      hfiber (Quotient.out q₁) (Quotient.out q₂) h
    have hrel : (QuotientGroup.leftRel (N₀.subgroupOf G₀)).r (Quotient.out q₁) (Quotient.out q₂) :=
      (QuotientGroup.leftRel_apply).2 hr
    calc q₁ = ⟦Quotient.out q₁⟧ := (Quotient.out_eq q₁).symm
      _ = ⟦Quotient.out q₂⟧ := Quotient.sound hrel
      _ = q₂ := Quotient.out_eq q₂
  rw [hkm, hN]
  exact Nat.mul_le_mul hq le_rfl

lemma Sp_le_GammaSp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) : Sp K V B ≤ GammaSp K V B := by
  rintro g ⟨L, hBL, rfl⟩
  refine ⟨RingEquiv.refl K, 1, one_ne_zero, fun x y => L.map_add x y, fun a x => L.map_smul a x,
    fun x y => ?_⟩
  change B (L x) (L y) = 1 * RingEquiv.refl K (B x y)
  rw [hBL x y, one_mul]
  rfl

lemma GUV_le_GammaUV {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : V → V → K) : GUV K V B ≤ GammaUV K V B := by
  rintro g ⟨L, rfl, hBL⟩
  refine ⟨GLV_le_GammaL K V ⟨L, rfl⟩, RingEquiv.refl K, 1, one_ne_zero,
    fun a x => L.map_smul a x, fun x y => ?_⟩
  change B (L x) (L y) = 1 * RingEquiv.refl K (B x y)
  simpa using hBL x y

private lemma card_GammaSp_le_mul_Sp {p f d : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (_ : 1 ≤ d)
    (B : LinearMap.BilinForm (GaloisField p f) (Fin d → GaloisField p f)) :
    Nat.card (GammaSp (GaloisField p f) (Fin d → GaloisField p f) B) ≤
      f * (p ^ f - 1) * Nat.card (Sp (GaloisField p f) (Fin d → GaloisField p f) B) := by
  let K := GaloisField p f
  let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Finite (K ≃+* K) := Finite.of_injective _ DFunLike.coe_injective
  let φ : GammaSp K V B → (K ≃+* K) × Kˣ := fun g =>
    (Classical.choose g.2,
      Units.mk0 (Classical.choose (Classical.choose_spec g.2))
        (Classical.choose_spec (Classical.choose_spec g.2)).1)
  have hle := card_le_mul_of_witness (GammaSp K V B) (Sp K V B) (Sp_le_GammaSp B) φ (fun g₁ g₂ h => by
    have h1 := Classical.choose_spec (Classical.choose_spec g₁.2)
    have h2 := Classical.choose_spec (Classical.choose_spec g₂.2)
    have hσ : Classical.choose g₁.2 = Classical.choose g₂.2 := congrArg Prod.fst h
    have hc : Classical.choose (Classical.choose_spec g₁.2) =
        Classical.choose (Classical.choose_spec g₂.2) := congrArg Units.val (congrArg Prod.snd h)
    obtain ⟨hc1, ha1, hs1, hb1⟩ := h1
    obtain ⟨hc2, ha2, hs2, hb2⟩ := h2
    have hgi : ∀ z : V, g₁.1 ((g₁.1)⁻¹ z) = z := fun z => by
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
    have hg1_inv_add : ∀ x y, (g₁.1)⁻¹ (x + y) = (g₁.1)⁻¹ x + (g₁.1)⁻¹ y := fun x y =>
      g₁.1.injective (by rw [ha1, hgi, hgi, hgi])
    have hg1_inv_smul : ∀ (a : K) x, (g₁.1)⁻¹ (a • x) = (Classical.choose g₁.2).symm a • (g₁.1)⁻¹ x := fun a x =>
      g₁.1.injective (by rw [hs1, hgi, hgi, RingEquiv.apply_symm_apply])
    have hg1_inv_B : ∀ x y, B ((g₁.1)⁻¹ x) ((g₁.1)⁻¹ y) =
        (Classical.choose g₁.2).symm (Classical.choose (Classical.choose_spec g₁.2))⁻¹ *
          (Classical.choose g₁.2).symm (B x y) := by
      intro x y
      have hb' := hb1 ((g₁.1)⁻¹ x) ((g₁.1)⁻¹ y)
      rw [hgi, hgi] at hb'
      rw [hb', map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1,
        map_one, one_mul]
    let L : V ≃ₗ[K] V :=
      { toEquiv := (g₁⁻¹ * g₂).1
        map_add' := fun x y => by
          change (g₁.1)⁻¹ (g₂.1 (x + y)) = (g₁.1)⁻¹ (g₂.1 x) + (g₁.1)⁻¹ (g₂.1 y)
          rw [ha2, hg1_inv_add]
        map_smul' := fun a x => by
          change (g₁.1)⁻¹ (g₂.1 (a • x)) = a • (g₁.1)⁻¹ (g₂.1 x)
          rw [hs2, hg1_inv_smul, ← hσ, RingEquiv.symm_apply_apply] }
    refine ⟨L, fun x y => ?_, rfl⟩
    change B ((g₁.1)⁻¹ (g₂.1 x)) ((g₁.1)⁻¹ (g₂.1 y)) = B x y
    rw [hg1_inv_B, hb2, map_mul, ← hc, ← hσ, RingEquiv.symm_apply_apply,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1, map_one, one_mul])
  have hcard : Nat.card ((K ≃+* K) × Kˣ) = f * (p ^ f - 1) := by
    rw [Nat.card_prod, card_ringAut_galoisField p (by omega : f ≠ 0),
      card_units_galoisField_eq p f hf]
  exact hle.trans (Nat.mul_le_mul_right _ hcard.le)

private lemma card_GammaUV_le_mul_SUV {p f d : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd : 1 ≤ d)
    (B : (Fin d → GaloisField p f) → (Fin d → GaloisField p f) → GaloisField p f) :
    Nat.card (GammaUV (GaloisField p f) (Fin d → GaloisField p f) B) ≤
      f * (p ^ f - 1) ^ 2 * Nat.card (SUV (GaloisField p f) (Fin d → GaloisField p f) B) := by
  let K := GaloisField p f
  let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Finite (K ≃+* K) := Finite.of_injective _ DFunLike.coe_injective
  let φ : GammaUV K V B → (K ≃+* K) × Kˣ := fun g =>
    (Classical.choose g.2.2,
      Units.mk0 (Classical.choose (Classical.choose_spec g.2.2))
        (Classical.choose_spec (Classical.choose_spec g.2.2)).1)
  have h1 := card_le_mul_of_witness (GammaUV K V B) (GUV K V B) (GUV_le_GammaUV B) φ (fun g₁ g₂ h => by
    have h1 := Classical.choose_spec (Classical.choose_spec g₁.2.2)
    have h2 := Classical.choose_spec (Classical.choose_spec g₂.2.2)
    have hσ : Classical.choose g₁.2.2 = Classical.choose g₂.2.2 := congrArg Prod.fst h
    have hc : Classical.choose (Classical.choose_spec g₁.2.2) =
        Classical.choose (Classical.choose_spec g₂.2.2) := congrArg Units.val (congrArg Prod.snd h)
    obtain ⟨hc1, hs1, hb1⟩ := h1
    obtain ⟨hc2, hs2, hb2⟩ := h2
    obtain ⟨_, ha1, _⟩ := g₁.2.1
    obtain ⟨_, ha2, _⟩ := g₂.2.1
    have hgi : ∀ z : V, g₁.1 ((g₁.1)⁻¹ z) = z := fun z => by
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
    have hg1_inv_add : ∀ x y, (g₁.1)⁻¹ (x + y) = (g₁.1)⁻¹ x + (g₁.1)⁻¹ y := fun x y =>
      g₁.1.injective (by rw [ha1, hgi, hgi, hgi])
    have hg1_inv_smul : ∀ (a : K) x, (g₁.1)⁻¹ (a • x) = (Classical.choose g₁.2.2).symm a • (g₁.1)⁻¹ x := fun a x =>
      g₁.1.injective (by rw [hs1, hgi, hgi, RingEquiv.apply_symm_apply])
    have hg1_inv_B : ∀ x y, B ((g₁.1)⁻¹ x) ((g₁.1)⁻¹ y) =
        (Classical.choose g₁.2.2).symm (Classical.choose (Classical.choose_spec g₁.2.2))⁻¹ *
          (Classical.choose g₁.2.2).symm (B x y) := by
      intro x y
      have hb' := hb1 ((g₁.1)⁻¹ x) ((g₁.1)⁻¹ y)
      rw [hgi, hgi] at hb'
      rw [hb', map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1,
        map_one, one_mul]
    let L : V ≃ₗ[K] V :=
      { toEquiv := (g₁⁻¹ * g₂).1
        map_add' := fun x y => by
          change (g₁.1)⁻¹ (g₂.1 (x + y)) = (g₁.1)⁻¹ (g₂.1 x) + (g₁.1)⁻¹ (g₂.1 y)
          rw [ha2, hg1_inv_add]
        map_smul' := fun a x => by
          change (g₁.1)⁻¹ (g₂.1 (a • x)) = a • (g₁.1)⁻¹ (g₂.1 x)
          rw [hs2, hg1_inv_smul, ← hσ, RingEquiv.symm_apply_apply] }
    refine ⟨L, rfl, fun x y => ?_⟩
    change B ((g₁.1)⁻¹ (g₂.1 x)) ((g₁.1)⁻¹ (g₂.1 y)) = B x y
    rw [hg1_inv_B, hb2, map_mul, ← hc, ← hσ, RingEquiv.symm_apply_apply,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1, map_one, one_mul])
  have h2 : Nat.card (GUV K V B) ≤ Nat.card Kˣ * Nat.card (SUV K V B) := by
    let ψ : GUV K V B → Kˣ := fun g => LinearEquiv.det (Classical.choose g.2)
    refine card_le_mul_of_witness (GUV K V B) (SUV K V B) inf_le_left ψ (fun g₁ g₂ h => ?_)
    have hg1_spec := Classical.choose_spec g₁.2
    have hg2_spec := Classical.choose_spec g₂.2
    let L₁ := Classical.choose g₁.2
    let L₂ := Classical.choose g₂.2
    have hL₁_eq : g₁.1 = L₁.toEquiv := hg1_spec.1
    have hL₂_eq : g₂.1 = L₂.toEquiv := hg2_spec.1
    refine ⟨(GUV K V B).mul_mem ((GUV K V B).inv_mem g₁.2) g₂.2, L₂.trans L₁.symm, ?_, ?_⟩
    · change LinearEquiv.det (L₂.trans L₁.symm) = 1
      rw [LinearEquiv.det_trans]
      change LinearEquiv.det L₁⁻¹ * LinearEquiv.det L₂ = 1
      rw [map_inv]
      change L₁.det⁻¹ * L₂.det = 1
      have hd_eq : L₁.det = L₂.det := h
      rw [hd_eq, inv_mul_cancel]
    · apply Equiv.ext; intro x
      change L₁.symm (L₂.toEquiv x) = (g₁.1)⁻¹ (g₂.1 x)
      rw [← hL₂_eq]
      exact g₁.1.injective (by
        change g₁.1 (L₁.symm (g₂.1 x)) = g₁.1 ((g₁.1)⁻¹ (g₂.1 x))
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hL₁_eq]
        exact L₁.apply_symm_apply _)
  have hcard1 : Nat.card ((K ≃+* K) × Kˣ) = f * (p ^ f - 1) := by
    rw [Nat.card_prod, card_ringAut_galoisField p (by omega : f ≠ 0),
      card_units_galoisField_eq p f hf]
  have hcard2 : Nat.card Kˣ = p ^ f - 1 := card_units_galoisField_eq p f hf
  calc Nat.card (GammaUV K V B) ≤ Nat.card ((K ≃+* K) × Kˣ) * Nat.card (GUV K V B) := h1
    _ ≤ (f * (p ^ f - 1)) * (Nat.card Kˣ * Nat.card (SUV K V B)) := Nat.mul_le_mul hcard1.le h2
    _ = (f * (p ^ f - 1)) * ((p ^ f - 1) * Nat.card (SUV K V B)) := by rw [hcard2]
    _ = f * (p ^ f - 1) ^ 2 * Nat.card (SUV K V B) := by ring

private lemma card_GammaOV_le_mul_OmegaV (hTrans : ClassicalPolarGeneration)
    {p e d : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd : 5 ≤ d)
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate) :
    Nat.card (GammaOV (GaloisField p e) (Fin d → GaloisField p e) Q) ≤
      4 * e * (p ^ e - 1) * Nat.card (OmegaV (GaloisField p e) (Fin d → GaloisField p e) Q) := by
  let K := GaloisField p e
  let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Finite (K ≃+* K) := Finite.of_injective _ DFunLike.coe_injective
  let φ : GammaOV K V Q → (K ≃+* K) × Kˣ := fun g =>
    (Classical.choose g.2.2,
      Units.mk0 (Classical.choose (Classical.choose_spec g.2.2))
        (Classical.choose_spec (Classical.choose_spec g.2.2)).1)
  have h1 := card_le_mul_of_witness (GammaOV K V Q) (GOV K V Q) (GOV_le_GammaOV Q) φ (fun g₁ g₂ h => by
    have h1 := Classical.choose_spec (Classical.choose_spec g₁.2.2)
    have h2 := Classical.choose_spec (Classical.choose_spec g₂.2.2)
    have hσ : Classical.choose g₁.2.2 = Classical.choose g₂.2.2 := congrArg Prod.fst h
    have hc : Classical.choose (Classical.choose_spec g₁.2.2) =
        Classical.choose (Classical.choose_spec g₂.2.2) := congrArg Units.val (congrArg Prod.snd h)
    obtain ⟨hc1, hs1, hq1⟩ := h1
    obtain ⟨hc2, hs2, hq2⟩ := h2
    obtain ⟨_, ha1, _⟩ := g₁.2.1
    obtain ⟨_, ha2, _⟩ := g₂.2.1
    have hgi : ∀ z : V, g₁.1 ((g₁.1)⁻¹ z) = z := fun z => by
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
    have hg1_inv_add : ∀ x y, (g₁.1)⁻¹ (x + y) = (g₁.1)⁻¹ x + (g₁.1)⁻¹ y := fun x y =>
      g₁.1.injective (by rw [ha1, hgi, hgi, hgi])
    have hg1_inv_smul : ∀ (a : K) x, (g₁.1)⁻¹ (a • x) = (Classical.choose g₁.2.2).symm a • (g₁.1)⁻¹ x := fun a x =>
      g₁.1.injective (by rw [hs1, hgi, hgi, RingEquiv.apply_symm_apply])
    have hg1_inv_Q : ∀ x, Q ((g₁.1)⁻¹ x) =
        (Classical.choose g₁.2.2).symm (Classical.choose (Classical.choose_spec g₁.2.2))⁻¹ *
          (Classical.choose g₁.2.2).symm (Q x) := by
      intro x
      have hq' := hq1 ((g₁.1)⁻¹ x)
      rw [hgi] at hq'
      rw [hq', map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1,
        map_one, one_mul]
    let L : V ≃ₗ[K] V :=
      { toEquiv := (g₁⁻¹ * g₂).1
        map_add' := fun x y => by
          change (g₁.1)⁻¹ (g₂.1 (x + y)) = (g₁.1)⁻¹ (g₂.1 x) + (g₁.1)⁻¹ (g₂.1 y)
          rw [ha2, hg1_inv_add]
        map_smul' := fun a x => by
          change (g₁.1)⁻¹ (g₂.1 (a • x)) = a • (g₁.1)⁻¹ (g₂.1 x)
          rw [hs2, hg1_inv_smul, ← hσ, RingEquiv.symm_apply_apply] }
    refine ⟨L, rfl, fun x => ?_⟩
    change Q ((g₁.1)⁻¹ (g₂.1 x)) = Q x
    rw [hg1_inv_Q, hq2, map_mul, ← hc, ← hσ, RingEquiv.symm_apply_apply,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1, map_one, one_mul])
  have hcard1 : Nat.card ((K ≃+* K) × Kˣ) = e * (p ^ e - 1) := by
    rw [Nat.card_prod, card_ringAut_galoisField p (by omega : e ≠ 0),
      card_units_galoisField_eq p e he]
  have hOm_le_SO : OmegaV K V Q ≤ SOV K V Q := by
    rw [OmegaV, Subgroup.commutator_le]
    intro a ha b hb
    rw [commutatorElement_def]
    exact (SOV K V Q).mul_mem ((SOV K V Q).mul_mem ((SOV K V Q).mul_mem ha hb)
      ((SOV K V Q).inv_mem ha)) ((SOV K V Q).inv_mem hb)
  have hOm_le_GO : OmegaV K V Q ≤ GOV K V Q := hOm_le_SO.trans inf_le_left
  have hG_O_idx : Nat.card (GOV K V Q) ≤ 4 * Nat.card (OmegaV K V Q) := by
    obtain ⟨_, _, _, _, h2, hodd⟩ := hTrans.2 p e d Q he hd hQnd
    have hmap_eq : ∀ H₀ G₀ : Subgroup (Perm V), H₀ ≤ G₀ →
        Nat.card (H₀.subgroupOf G₀) = Nat.card H₀ := fun H₀ G₀ hHG =>
      Nat.card_congr (Equiv.ofBijective (fun x => ⟨x.1.1, x.2⟩)
        ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : H₀ => (z : Perm V)) h)),
         fun ⟨x, hx⟩ => ⟨⟨⟨x, hHG hx⟩, hx⟩, rfl⟩⟩)
    by_cases hp2 : p = 2
    · obtain ⟨hidx2, _⟩ := h2 hp2
      have hmul := Subgroup.index_mul_card ((OmegaV K V Q).subgroupOf (GOV K V Q))
      rw [hidx2, hmap_eq (OmegaV K V Q) (GOV K V Q) hOm_le_GO] at hmul
      omega
    · obtain ⟨hidxGS, hidxSO, _⟩ := hodd hp2
      have h1_idx := Subgroup.index_mul_card ((SOV K V Q).subgroupOf (GOV K V Q))
      have h2_idx := Subgroup.index_mul_card ((OmegaV K V Q).subgroupOf (SOV K V Q))
      rw [hidxGS, hmap_eq (SOV K V Q) (GOV K V Q) inf_le_left] at h1_idx
      rw [hidxSO, hmap_eq (OmegaV K V Q) (SOV K V Q) hOm_le_SO] at h2_idx
      omega
  calc Nat.card (GammaOV K V Q) ≤ Nat.card ((K ≃+* K) × Kˣ) * Nat.card (GOV K V Q) := h1
    _ ≤ (e * (p ^ e - 1)) * (4 * Nat.card (OmegaV K V Q)) := Nat.mul_le_mul hcard1.le hG_O_idx
    _ = 4 * e * (p ^ e - 1) * Nat.card (OmegaV K V Q) := by ring

/-- Bundle of a tensor-product semilinear group `G_ext ≤ ΓL(K, A ⊗_K B)` with `g(u ⊗ w) = gA u ⊗ gB w`. -/
private structure IsTensorSemilinear {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (G_ext : Subgroup (Perm (TensorProduct K A B))) : Prop where
  le_gammaL : G_ext ≤ GammaL K (TensorProduct K A B)
  split : ∀ g ∈ G_ext, ∃ (σ : K ≃+* K) (gA : Perm A) (gB : Perm B),
    (∀ x y, gA (x + y) = gA x + gA y) ∧ (∀ (c : K) x, gA (c • x) = σ c • gA x) ∧
    (∀ x y, gB (x + y) = gB x + gB y) ∧ (∀ (c : K) x, gB (c • x) = σ c • gB x) ∧
    ∀ u w, (g : Perm _) (u ⊗ₜ[K] w) = (gA u) ⊗ₜ[K] (gB w)

private lemma tensor_eq_projPerm {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [Module.Finite K A] [Nontrivial A] [AddCommGroup B] [Module K B] [Module.Finite K B] [Nontrivial B]
    {g₁ g₂ : Perm A} (hg₁ : g₁ ∈ GammaL K A) (hg₂ : g₂ ∈ GammaL K A)
    {h₁ h₂ : Perm B} (hh₁ : h₁ ∈ GammaL K B) (hh₂ : h₂ ∈ GammaL K B)
    (heq : ∀ (u : A) (w : B), (g₁ u) ⊗ₜ[K] (h₁ w) = (g₂ u) ⊗ₜ[K] (h₂ w)) :
    projPerm ⟨g₁, hg₁⟩ = projPerm ⟨g₂, hg₂⟩ ∧ projPerm ⟨h₁, hh₁⟩ = projPerm ⟨h₂, hh₂⟩ := by
  constructor
  · apply Equiv.ext
    intro p
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : B)
    have hhw : h₁ w₀ ≠ 0 := by
      intro h0
      exact hw₀ (h₁.injective (h0.trans (GammaL_map_zero K B hh₁).symm))
    obtain ⟨ψ₀, hψ₀⟩ := exists_dual_ne_zero (K := K) hhw
    let ψ : Module.Dual K B := (ψ₀ (h₁ w₀))⁻¹ • ψ₀
    have hψ1 : ψ (h₁ w₀) = 1 := by simp [ψ, inv_mul_cancel₀ hψ₀]
    have hscale : ∀ u : A, g₁ u = ψ (h₂ w₀) • g₂ u := fun u => by
      have hs := congrArg (tensorLeftSlice ψ) (heq u w₀)
      simpa [tensorLeftSlice_tmul, hψ1] using hs
    have hscal_ne : ψ (h₂ w₀) ≠ 0 := by
      intro h0
      obtain ⟨u₀, hu₀⟩ := exists_ne (0 : A)
      have hgu : g₁ u₀ = 0 := by rw [hscale u₀, h0, zero_smul]
      exact hu₀ (g₁.injective (hgu.trans (GammaL_map_zero K A hg₁).symm))
    have hp1 : g₁ p.rep ≠ 0 := fun h0 => p.rep_ne_zero (g₁.injective (h0.trans (GammaL_map_zero K A hg₁).symm))
    have hp2 : g₂ p.rep ≠ 0 := fun h0 => p.rep_ne_zero (g₂.injective (h0.trans (GammaL_map_zero K A hg₂).symm))
    rw [← Projectivization.mk_rep p, projPerm_mk ⟨g₁, hg₁⟩ p.rep p.rep_ne_zero hp1,
      projPerm_mk ⟨g₂, hg₂⟩ p.rep p.rep_ne_zero hp2]
    exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨Units.mk0 _ hscal_ne, (hscale p.rep).symm⟩
  · apply Equiv.ext
    intro p
    obtain ⟨u₀, hu₀⟩ := exists_ne (0 : A)
    have hgu : g₁ u₀ ≠ 0 := by
      intro h0
      exact hu₀ (g₁.injective (h0.trans (GammaL_map_zero K A hg₁).symm))
    obtain ⟨φ₀, hφ₀⟩ := exists_dual_ne_zero (K := K) hgu
    let φ : Module.Dual K A := (φ₀ (g₁ u₀))⁻¹ • φ₀
    have hφ1 : φ (g₁ u₀) = 1 := by simp [φ, inv_mul_cancel₀ hφ₀]
    have hscale : ∀ w : B, h₁ w = φ (g₂ u₀) • h₂ w := fun w => by
      have hs := congrArg (tensorRightSlice φ) (heq u₀ w)
      simpa [tensorRightSlice_tmul, hφ1] using hs
    have hscal_ne : φ (g₂ u₀) ≠ 0 := by
      intro h0
      obtain ⟨w₀, hw₀⟩ := exists_ne (0 : B)
      have hhw : h₁ w₀ = 0 := by rw [hscale w₀, h0, zero_smul]
      exact hw₀ (h₁.injective (hhw.trans (GammaL_map_zero K B hh₁).symm))
    have hp1 : h₁ p.rep ≠ 0 := fun h0 => p.rep_ne_zero (h₁.injective (h0.trans (GammaL_map_zero K B hh₁).symm))
    have hp2 : h₂ p.rep ≠ 0 := fun h0 => p.rep_ne_zero (h₂.injective (h0.trans (GammaL_map_zero K B hh₂).symm))
    rw [← Projectivization.mk_rep p, projPerm_mk ⟨h₁, hh₁⟩ p.rep p.rep_ne_zero hp1,
      projPerm_mk ⟨h₂, hh₂⟩ p.rep p.rep_ne_zero hp2]
    exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨Units.mk0 _ hscal_ne, (hscale p.rep).symm⟩

private lemma isTensor_projHoms {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [Module.Finite K A] [Nontrivial A] [AddCommGroup B] [Module K B] [Module.Finite K B] [Nontrivial B]
    {G_ext : Subgroup (Perm (TensorProduct K A B))} (ht : IsTensorSemilinear G_ext) :
    ∃ (πA : G_ext →* PGammaL K A) (πB : G_ext →* PGammaL K B),
      (∀ (g : G_ext) (_ : K ≃+* K) (gA : Perm A) (gB : Perm B)
        (hgA : gA ∈ GammaL K A) (hgB : gB ∈ GammaL K B),
        (∀ u w, (g : Perm _) (u ⊗ₜ[K] w) = (gA u) ⊗ₜ[K] (gB w)) →
        (πA g : Perm (ℙ K A)) = projPerm ⟨gA, hgA⟩ ∧
        (πB g : Perm (ℙ K B)) = projPerm ⟨gB, hgB⟩) := by
  have hmemA : ∀ g : G_ext, Classical.choose (Classical.choose_spec (ht.split g.1 g.2)) ∈ GammaL K A :=
    fun g => ⟨Classical.choose (ht.split g.1 g.2),
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ht.split g.1 g.2)))).1,
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ht.split g.1 g.2)))).2.1⟩
  have hmemB : ∀ g : G_ext,
      Classical.choose (Classical.choose_spec (Classical.choose_spec (ht.split g.1 g.2))) ∈ GammaL K B :=
    fun g => ⟨Classical.choose (ht.split g.1 g.2),
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ht.split g.1 g.2)))).2.2.1,
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ht.split g.1 g.2)))).2.2.2.1⟩
  have hprojA_mem : ∀ g : G_ext, projPerm ⟨_, hmemA g⟩ ∈ PGammaL K A := fun g =>
    by rw [@PGammaL_eq_range K A _ _ _]; exact ⟨⟨_, hmemA g⟩, rfl⟩
  have hprojB_mem : ∀ g : G_ext, projPerm ⟨_, hmemB g⟩ ∈ PGammaL K B := fun g =>
    by rw [@PGammaL_eq_range K B _ _ _]; exact ⟨⟨_, hmemB g⟩, rfl⟩
  have hspec : ∀ (g : G_ext) (u : A) (w : B),
      (g : Perm _) (u ⊗ₜ[K] w) =
        (Classical.choose (Classical.choose_spec (ht.split g.1 g.2)) u) ⊗ₜ[K]
          (Classical.choose (Classical.choose_spec (Classical.choose_spec (ht.split g.1 g.2))) w) :=
    fun g => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ht.split g.1 g.2)))).2.2.2.2
  have huniq : ∀ (g : G_ext) (gA : Perm A) (gB : Perm B) (hgA : gA ∈ GammaL K A) (hgB : gB ∈ GammaL K B),
      (∀ u w, (g : Perm _) (u ⊗ₜ[K] w) = (gA u) ⊗ₜ[K] (gB w)) →
      projPerm ⟨_, hmemA g⟩ = projPerm ⟨gA, hgA⟩ ∧ projPerm ⟨_, hmemB g⟩ = projPerm ⟨gB, hgB⟩ :=
    fun g gA gB hgA hgB heq => tensor_eq_projPerm (hmemA g) hgA (hmemB g) hgB (fun u w => (hspec g u w).symm.trans (heq u w))
  let πA : G_ext →* PGammaL K A :=
    { toFun := fun g => ⟨projPerm ⟨_, hmemA g⟩, hprojA_mem g⟩
      map_one' := by
        apply Subtype.ext
        exact (huniq 1 1 1 (GammaL K A).one_mem (GammaL K B).one_mem (fun _ _ => rfl)).1.trans
          (projHom K A).map_one
      map_mul' := fun g₁ g₂ => by
        apply Subtype.ext
        have hg12A : (⟨_, hmemA g₁⟩ * ⟨_, hmemA g₂⟩ : GammaL K A).1 ∈ GammaL K A :=
          (GammaL K A).mul_mem (hmemA g₁) (hmemA g₂)
        have hg12B : (⟨_, hmemB g₁⟩ * ⟨_, hmemB g₂⟩ : GammaL K B).1 ∈ GammaL K B :=
          (GammaL K B).mul_mem (hmemB g₁) (hmemB g₂)
        have heq12 := (huniq (g₁ * g₂) _ _ hg12A hg12B (fun u w => by
          change (g₁.1 * g₂.1) (u ⊗ₜ[K] w) = _
          rw [Perm.mul_apply, hspec g₂, hspec g₁]
          rfl)).1
        exact heq12.trans ((projHom K A).map_mul ⟨_, hmemA g₁⟩ ⟨_, hmemA g₂⟩) }
  let πB : G_ext →* PGammaL K B :=
    { toFun := fun g => ⟨projPerm ⟨_, hmemB g⟩, hprojB_mem g⟩
      map_one' := by
        apply Subtype.ext
        exact (huniq 1 1 1 (GammaL K A).one_mem (GammaL K B).one_mem (fun _ _ => rfl)).2.trans
          (projHom K B).map_one
      map_mul' := fun g₁ g₂ => by
        apply Subtype.ext
        have hg12A : (⟨_, hmemA g₁⟩ * ⟨_, hmemA g₂⟩ : GammaL K A).1 ∈ GammaL K A :=
          (GammaL K A).mul_mem (hmemA g₁) (hmemA g₂)
        have hg12B : (⟨_, hmemB g₁⟩ * ⟨_, hmemB g₂⟩ : GammaL K B).1 ∈ GammaL K B :=
          (GammaL K B).mul_mem (hmemB g₁) (hmemB g₂)
        have heq12 := (huniq (g₁ * g₂) _ _ hg12A hg12B (fun u w => by
          change (g₁.1 * g₂.1) (u ⊗ₜ[K] w) = _
          rw [Perm.mul_apply, hspec g₂, hspec g₁]
          rfl)).2
        exact heq12.trans ((projHom K B).map_mul ⟨_, hmemB g₁⟩ ⟨_, hmemB g₂⟩) }
  exact ⟨πA, πB, fun g _ gA gB hgA hgB heq => huniq g gA gB hgA hgB heq⟩

private lemma perm_eq_of_tmul_eq {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] {g₁ g₂ : Perm (TensorProduct K A B)}
    (hg₁ : g₁ ∈ GammaL K (TensorProduct K A B)) (hg₂ : g₂ ∈ GammaL K (TensorProduct K A B))
    (ht : ∀ (u : A) (w : B), g₁ (u ⊗ₜ[K] w) = g₂ (u ⊗ₜ[K] w)) : g₁ = g₂ := by
  ext x
  have ⟨_, ha₁, _⟩ := hg₁
  have ⟨_, ha₂, _⟩ := hg₂
  induction x using TensorProduct.inductionOn with
  | tmul u w => exact ht u w
  | add x y hx hy => rw [ha₁, ha₂, hx, hy]

private lemma isTensor_card_le {K A B : Type*} [Field K] [Fintype K] [AddCommGroup A] [Module K A]
    [Module.Finite K A] [Finite A] [Nontrivial A] [AddCommGroup B] [Module K B]
    [Module.Finite K B] [Finite B] [Nontrivial B]
    (hd2 : 2 ≤ Module.finrank K A)
    {G_ext : Subgroup (Perm (TensorProduct K A B))} (ht : IsTensorSemilinear G_ext)
    (πA : G_ext →* PGammaL K A) (πB : G_ext →* PGammaL K B)
    (hcompat : ∀ (g : G_ext) (_ : K ≃+* K) (gA : Perm A) (gB : Perm B)
      (hgA : gA ∈ GammaL K A) (hgB : gB ∈ GammaL K B),
      (∀ u w, (g : Perm _) (u ⊗ₜ[K] w) = (gA u) ⊗ₜ[K] (gB w)) →
      (πA g : Perm (ℙ K A)) = projPerm ⟨gA, hgA⟩ ∧
      (πB g : Perm (ℙ K B)) = projPerm ⟨gB, hgB⟩) :
    let H_A := πA.range.map (PGammaL K A).subtype
    let G_A := (H_A.comap (projHom K A)).map (GammaL K A).subtype
    Nat.card G_ext ≤ Nat.card G_A * Nat.card (PGammaL K B) := by
  classical
  intro H_A G_A
  have hHA_le : H_A ≤ PGammaL K A := by
    rintro x ⟨y, -, rfl⟩; exact y.2
  have hG_A_spec := lift_PGammaL_card_and_proj (K := K) (V := A) hd2 hHA_le
  have hG_A_card : Nat.card G_A = (Fintype.card K - 1) * Nat.card H_A := hG_A_spec.1
  have hHA_card : Nat.card H_A = Nat.card πA.range :=
    Subgroup.card_map_of_injective (Subgroup.subtype_injective _)
  let ψ : G_ext →* PGammaL K A × PGammaL K B := πA.prod πB
  have hkm := Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv] at hkm
  have hrange : Nat.card ψ.range ≤ Nat.card H_A * Nat.card (PGammaL K B) := by
    have hle : Nat.card ψ.range ≤ Nat.card (H_A × PGammaL K B) := by
      refine Nat.card_le_card_of_injective (fun z => (⟨(z.1.1 : Perm (ℙ K A)), by
        obtain ⟨g, hg⟩ := z.2
        have h1 : (πA g : Perm (ℙ K A)) = (z.1.1 : Perm (ℙ K A)) := congrArg (fun p => (p.1 : Perm (ℙ K A))) hg
        rw [← h1]
        exact ⟨πA g, MonoidHom.mem_range.2 ⟨g, rfl⟩, rfl⟩⟩, z.1.2)) ?_
      intro a b h
      have hfst := congrArg Prod.fst h
      have hsnd := congrArg Prod.snd h
      apply Subtype.ext; apply Prod.ext
      · exact Subtype.ext (congrArg (fun p : H_A => (p : Perm (ℙ K A))) hfst)
      · exact hsnd
    rwa [Nat.card_prod] at hle
  have hker : Nat.card ψ.ker ≤ Fintype.card K - 1 := by
    let sc : Kˣ →* Perm (TensorProduct K A B) :=
      { toFun := fun c => (scalarHom K (TensorProduct K A B) c : Perm _)
        map_one' := by simp
        map_mul' := fun c₁ c₂ => by simp }
    have hker_sub : ∀ g : ψ.ker, ∃ c : Kˣ, g.1.1 = sc c := by
      rintro ⟨g, hg⟩
      have hA1 : πA g = 1 := (Prod.ext_iff.1 hg).1
      have hB1 : πB g = 1 := (Prod.ext_iff.1 hg).2
      obtain ⟨σ, gA, gB, haA, hsA, haB, hsB, heq⟩ := ht.split g.1 g.2
      have hgA : gA ∈ GammaL K A := ⟨σ, haA, hsA⟩
      have hgB : gB ∈ GammaL K B := ⟨σ, haB, hsB⟩
      have hc := hcompat g σ gA gB hgA hgB heq
      have hpA : (⟨gA, hgA⟩ : GammaL K A) ∈ (projHom K A).ker := by
        rw [MonoidHom.mem_ker]
        exact hc.1.symm.trans (congrArg Subtype.val hA1)
      rw [gammaL_ker_projHom_eq_scalars hd2] at hpA
      obtain ⟨cA, hcA⟩ := hpA
      have hgA_eq : ∀ u : A, gA u = (cA : K) • u := fun u =>
        congrArg (fun z : GammaL K A => (z : Perm A) u) hcA.symm
      have hσ_id : σ = RingEquiv.refl K := by
        ext k
        obtain ⟨u, hu⟩ := exists_ne (0 : A)
        have h1 : gA (k • u) = σ k • gA u := hsA k u
        rw [hgA_eq, hgA_eq, smul_smul, smul_smul, mul_comm] at h1
        have hsub : (k * (cA : K) - σ k * (cA : K)) • u = 0 := by rw [sub_smul, h1, sub_self]
        have hz : k * (cA : K) - σ k * (cA : K) = 0 := (smul_eq_zero.1 hsub).resolve_right hu
        have hmul : k * (cA : K) = σ k * (cA : K) := sub_eq_zero.1 hz
        exact (mul_right_cancel₀ cA.ne_zero hmul).symm
      have hgB_lin : gB ∈ GLV K B := by
        let L : B ≃ₗ[K] B :=
          { toEquiv := gB
            map_add' := haB
            map_smul' := fun k x => by change gB (k • x) = k • gB x; rw [hsB, hσ_id]; rfl }
        exact ⟨L, rfl⟩
      have hgB_sc : ∃ cB : Kˣ, ∀ w : B, gB w = (cB : K) • w := by
        by_cases hb2 : 2 ≤ Module.finrank K B
        · have hpB : (⟨gB, hgB⟩ : GammaL K B) ∈ (projHom K B).ker := by
            rw [MonoidHom.mem_ker]
            exact hc.2.symm.trans (congrArg Subtype.val hB1)
          rw [gammaL_ker_projHom_eq_scalars hb2] at hpB
          obtain ⟨cB, hcB⟩ := hpB
          exact ⟨cB, fun w => congrArg (fun z : GammaL K B => (z : Perm B) w) hcB.symm⟩
        · have hb1 : Module.finrank K B = 1 := by
            have : 0 < Module.finrank K B := Module.finrank_pos
            omega
          obtain ⟨w₀, hw₀⟩ := exists_ne (0 : B)
          have hspan : Submodule.span K ({w₀} : Set B) = ⊤ :=
            Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hw₀).trans hb1.symm)
          obtain ⟨L, hL⟩ := hgB_lin
          have hgw : L w₀ ∈ Submodule.span K ({w₀} : Set B) := hspan ▸ Submodule.mem_top
          rw [Submodule.mem_span_singleton] at hgw
          obtain ⟨c, hc0⟩ := hgw
          have hc_ne : c ≠ 0 := by
            rintro rfl; rw [zero_smul] at hc0
            exact hw₀ (L.injective (hc0.symm.trans L.map_zero.symm))
          refine ⟨Units.mk0 c hc_ne, fun w => ?_⟩
          have hw_sp : w ∈ Submodule.span K ({w₀} : Set B) := hspan ▸ Submodule.mem_top
          rw [Submodule.mem_span_singleton] at hw_sp
          obtain ⟨t, rfl⟩ := hw_sp
          rw [← hL]
          change L (t • w₀) = c • (t • w₀)
          rw [map_smul, ← hc0, smul_smul, smul_smul, mul_comm]
      obtain ⟨cB, hgB_eq⟩ := hgB_sc
      refine ⟨cA * cB, ?_⟩
      refine perm_eq_of_tmul_eq (ht.le_gammaL g.2) (scalarHom K (TensorProduct K A B) (cA * cB)).2 ?_
      intro u w
      rw [heq u w, hgA_eq u, hgB_eq w]
      change ((cA : K) • u) ⊗ₜ[K] ((cB : K) • w) = ((cA * cB : Kˣ) : K) • (u ⊗ₜ[K] w)
      rw [TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul,
        Units.val_mul, mul_comm (cB : K)]
    have hcard_ker : Nat.card ψ.ker ≤ Nat.card Kˣ := by
      refine Nat.card_le_card_of_injective (fun g => Classical.choose (hker_sub g)) ?_
      intro g₁ g₂ h
      have hg1 := Classical.choose_spec (hker_sub g₁)
      have hg2 := Classical.choose_spec (hker_sub g₂)
      apply Subtype.ext; apply Subtype.ext
      exact hg1.trans ((congrArg sc h).trans hg2.symm)
    calc Nat.card ψ.ker ≤ Nat.card Kˣ := hcard_ker
      _ = Fintype.card K - 1 := by rw [Nat.card_eq_fintype_card, Fintype.card_units]
  calc Nat.card G_ext = Nat.card ψ.range * Nat.card ψ.ker := hkm
    _ ≤ (Nat.card H_A * Nat.card (PGammaL K B)) * (Fintype.card K - 1) := Nat.mul_le_mul hrange hker
    _ = ((Fintype.card K - 1) * Nat.card H_A) * Nat.card (PGammaL K B) := by ring
    _ = Nat.card G_A * Nat.card (PGammaL K B) := by rw [hG_A_card]

private lemma c1_of_G_A_contradicts {p m : ℕ} [Fact p.Prime]
    {K A B : Type*} [Field K] [AddCommGroup A] [Module K A] [Module.Finite K A] [Nontrivial A]
    [AddCommGroup B] [Module K B] [Module.Finite K B] [Nontrivial B]
    {G₀ : Subgroup (Perm (Fin m → ZMod p))}
    (hIrr : ∀ W : Submodule (ZMod p) (Fin m → ZMod p),
      (∀ g ∈ G₀, g '' (W : Set _) = (W : Set _)) → W = ⊥ ∨ W = ⊤)
    (ι : (Fin m → ZMod p) ≃+ TensorProduct K A B)
    (ht : IsTensorSemilinear (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (πA : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →* PGammaL K A)
    (hcompat : ∀ (g : G₀.map (permCongrHom ι.toEquiv).toMonoidHom) (σ : K ≃+* K)
      (gA : Perm A) (gB : Perm B) (hgA : gA ∈ GammaL K A) (hgB : gB ∈ GammaL K B),
      (∀ u w, (g : Perm _) (u ⊗ₜ[K] w) = (gA u) ⊗ₜ[K] (gB w)) →
      (πA g : Perm (ℙ K A)) = projPerm ⟨gA, hgA⟩)
    (_hd2 : 2 ≤ Module.finrank K A) :
    let G_ext := G₀.map (permCongrHom ι.toEquiv).toMonoidHom
    let H_A := πA.range.map (PGammaL K A).subtype
    let G_A := (H_A.comap (projHom K A)).map (GammaL K A).subtype
    IsAschbacherC1 (K := K) G_A → False := by
  classical
  intro G_ext H_A G_A ⟨W_A, hW_ne_bot, hW_ne_top, hW_inv⟩
  let W_t : Submodule K (TensorProduct K A B) :=
    LinearMap.range (LinearMap.rTensor B W_A.subtype)
  have hW_t_ne_bot : W_t ≠ ⊥ := by
    rw [Submodule.ne_bot_iff] at hW_ne_bot ⊢
    obtain ⟨u, huW, hu0⟩ := hW_ne_bot
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : B)
    refine ⟨u ⊗ₜ[K] w₀, ⟨⟨u, huW⟩ ⊗ₜ[K] w₀, rfl⟩, tmul_ne_zero_of_ne_zero hu0 hw₀⟩
  have hW_t_ne_top : W_t ≠ ⊤ := by
    intro htop
    have hfin : Module.finrank K W_t = Module.finrank K (TensorProduct K A B) := by
      rw [htop, finrank_top]
    have hle_fin : Module.finrank K W_t ≤ Module.finrank K (TensorProduct K W_A B) :=
      LinearMap.finrank_range_le _
    rw [Module.finrank_tensorProduct] at hfin
    rw [Module.finrank_tensorProduct] at hle_fin
    have hB_pos : 0 < Module.finrank K B := Module.finrank_pos
    have hW_lt : Module.finrank K W_A < Module.finrank K A :=
      Submodule.finrank_lt hW_ne_top
    have hmul_lt : Module.finrank K W_A * Module.finrank K B <
        Module.finrank K A * Module.finrank K B :=
      Nat.mul_lt_mul_of_pos_right hW_lt hB_pos
    omega
  have hW_t_inv : ∀ g ∈ G_ext, g '' (W_t : Set _) = (W_t : Set _) := by
    have hsub_inv : ∀ g ∈ G_ext, ∀ x ∈ W_t, g x ∈ W_t := by
      intro g hg x hx
      obtain ⟨σ, gA, gB, haA, hsA, haB, hsB, heq⟩ := ht.split g hg
      have hgA_mem : gA ∈ GammaL K A := ⟨σ, haA, hsA⟩
      have hgB_mem : gB ∈ GammaL K B := ⟨σ, haB, hsB⟩
      have hproj := hcompat ⟨g, hg⟩ σ gA gB hgA_mem hgB_mem heq
      have hp_mem : projPerm ⟨gA, hgA_mem⟩ ∈ H_A := by
        rw [← hproj]
        exact ⟨πA ⟨g, hg⟩, MonoidHom.mem_range.2 ⟨⟨g, hg⟩, rfl⟩, rfl⟩
      have hgA_in_GA : gA ∈ G_A := by
        refine ⟨⟨gA, hgA_mem⟩, ?_, rfl⟩
        change (projHom K A) ⟨gA, hgA_mem⟩ ∈ H_A
        simpa [projHom] using hp_mem
      have hgA_W : ∀ u ∈ W_A, gA u ∈ W_A := fun u hu => by
        have h := hW_inv gA hgA_in_GA
        exact (Set.ext_iff.1 h (gA u)).1 ⟨u, hu, rfl⟩
      obtain ⟨y, rfl⟩ := hx
      obtain ⟨_, ha_g, _⟩ := ht.le_gammaL hg
      induction y using TensorProduct.inductionOn with
      | tmul u w =>
        change g (u.1 ⊗ₜ[K] w) ∈ W_t
        rw [heq u.1 w]
        exact ⟨⟨gA u.1, hgA_W u.1 u.2⟩ ⊗ₜ[K] (gB w), rfl⟩
      | add y₁ y₂ hy₁ hy₂ =>
        rw [map_add, ha_g]
        exact W_t.add_mem hy₁ hy₂
    intro g hg
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hsub_inv g hg y hy
    · intro hx
      exact ⟨g⁻¹ x, hsub_inv g⁻¹ (G_ext.inv_mem hg) x hx, by simp⟩
  let W₀ : Submodule (ZMod p) (Fin m → ZMod p) :=
    { carrier := {v | ι v ∈ W_t}
      zero_mem' := by simp
      add_mem' := fun hu hv => by simp [W_t.add_mem hu hv]
      smul_mem' := fun c v hv => by
        change ι (c • v) ∈ W_t
        rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, map_nsmul]
        exact W_t.nsmul_mem hv c.val }
  have hW₀_inv : ∀ g ∈ G₀, g '' (W₀ : Set _) = (W₀ : Set _) := by
    intro g hg
    have hg' : permCongrHom ι.toEquiv g ∈ G_ext := ⟨g, hg, rfl⟩
    have hinv' := hW_t_inv _ hg'
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change ι (g y) ∈ W_t
      have h1 : ι y ∈ W_t := hy
      have h2 : (permCongrHom ι.toEquiv g) (ι y) ∈ W_t :=
        (Set.ext_iff.1 hinv' _).1 ⟨ι y, h1, rfl⟩
      simpa [permCongrHom] using h2
    · intro hx
      refine ⟨g⁻¹ x, ?_, by simp⟩
      have hinv'' := hW_t_inv _ (G_ext.inv_mem hg')
      change ι (g⁻¹ x) ∈ W_t
      have h1 : (permCongrHom ι.toEquiv g⁻¹) (ι x) ∈ W_t :=
        (Set.ext_iff.1 hinv'' _).1 ⟨ι x, hx, rfl⟩
      simpa [permCongrHom] using h1
  rcases hIrr W₀ hW₀_inv with hbot | htop
  · apply hW_t_ne_bot
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx0 : ι.symm x ∈ W₀ := by change ι (ι.symm x) ∈ W_t; simpa using hx
    rw [hbot] at hx0
    exact ι.symm.injective (hx0.trans ι.symm.map_zero.symm)
  · apply hW_t_ne_top
    rw [Submodule.eq_top_iff']
    intro x
    have hx0 : ι.symm x ∈ W₀ := htop ▸ Submodule.mem_top
    change ι (ι.symm x) ∈ W_t at hx0
    simpa using hx0

private lemma c2_of_G_A_imprimitive {p m : ℕ} [Fact p.Prime]
    {K A B : Type*} [Field K] [AddCommGroup A] [Module K A] [Module.Finite K A] [Nontrivial A]
    [AddCommGroup B] [Module K B] [Module.Finite K B] [Nontrivial B]
    {G₀ : Subgroup (Perm (Fin m → ZMod p))}
    (ι : (Fin m → ZMod p) ≃+ TensorProduct K A B)
    (ht : IsTensorSemilinear (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (πA : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →* PGammaL K A)
    (hcompat : ∀ (g : G₀.map (permCongrHom ι.toEquiv).toMonoidHom) (σ : K ≃+* K)
      (gA : Perm A) (gB : Perm B) (hgA : gA ∈ GammaL K A) (hgB : gB ∈ GammaL K B),
      (∀ u w, (g : Perm _) (u ⊗ₜ[K] w) = (gA u) ⊗ₜ[K] (gB w)) →
      (πA g : Perm (ℙ K A)) = projPerm ⟨gA, hgA⟩)
    (hC2 : IsAschbacherC2 (K := K) ((πA.range.map (PGammaL K A).subtype).comap (projHom K A) |>.map (GammaL K A).subtype)) :
    IsLinearlyImprimitive (K := ZMod p) G₀ := by
  classical
  let G_ext := G₀.map (permCongrHom ι.toEquiv).toMonoidHom
  let H_A := πA.range.map (PGammaL K A).subtype
  let G_A := (H_A.comap (projHom K A)).map (GammaL K A).subtype
  obtain ⟨l, W, hl, hW_ne, _, hW_sup, hW_disj, hW_perm⟩ := hC2
  let Wt : Fin l → Submodule K (TensorProduct K A B) := fun i =>
    LinearMap.range (LinearMap.rTensor B (W i).subtype)
  let W₀ : Fin l → Submodule (ZMod p) (Fin m → ZMod p) := fun i =>
    { carrier := {v | ι v ∈ Wt i}
      zero_mem' := by simp
      add_mem' := fun hu hv => by simp [(Wt i).add_mem hu hv]
      smul_mem' := fun c v hv => by
        change ι (c • v) ∈ Wt i
        rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, map_nsmul]
        exact (Wt i).nsmul_mem hv c.val }
  have hWt_ne : ∀ i, Wt i ≠ ⊥ := fun i => by
    rw [Submodule.ne_bot_iff]
    obtain ⟨u, huW, hu0⟩ := (Submodule.ne_bot_iff _).1 (hW_ne i)
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : B)
    exact ⟨u ⊗ₜ[K] w₀, ⟨⟨u, huW⟩ ⊗ₜ[K] w₀, rfl⟩, tmul_ne_zero_of_ne_zero hu0 hw₀⟩
  have hWt_sup : iSup Wt = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul u w =>
      have hu : u ∈ iSup W := hW_sup ▸ Submodule.mem_top
      rw [Submodule.mem_iSup_iff_exists_finsupp] at hu
      obtain ⟨f, hfW, rfl⟩ := hu
      simp only [Finsupp.sum, TensorProduct.sum_tmul]
      refine Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ?_
      exact ⟨⟨f i, hfW i⟩ ⊗ₜ[K] w, rfl⟩
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  have hWt_disj : ∀ i, Disjoint (Wt i) (⨆ j ≠ i, Wt j) := by
    intro i
    rw [Submodule.disjoint_def]
    intro x hxi hxj
    obtain ⟨yi, rfl⟩ := hxi
    have hslice0 : ∀ ψ : Module.Dual K B, tensorLeftSlice ψ (LinearMap.rTensor B (W i).subtype yi) = 0 := by
      intro ψ
      have h1 : tensorLeftSlice ψ (LinearMap.rTensor B (W i).subtype yi) ∈ W i := by
        clear hxj
        induction yi using TensorProduct.inductionOn with
        | tmul u w => simp [tensorLeftSlice_tmul, (W i).smul_mem _ u.2]
        | add a b ha hb => rw [map_add, map_add]; exact (W i).add_mem ha hb
      have h2 : tensorLeftSlice ψ (LinearMap.rTensor B (W i).subtype yi) ∈ ⨆ j ≠ i, W j := by
        rw [Submodule.mem_iSup_iff_exists_finsupp] at hxj
        obtain ⟨f, hf, hfeq⟩ := hxj
        rw [← hfeq, map_finsuppSum]
        refine Submodule.sum_mem _ fun j _ => ?_
        by_cases hji : j = i
        · subst hji
          have hfj0 : f j = 0 := by simpa using hf j
          change tensorLeftSlice ψ (f j) ∈ _
          rw [hfj0, map_zero]
          exact Submodule.zero_mem _
        · have hj' : f j ∈ Wt j := by simpa [hji] using hf j
          obtain ⟨yj, hyj⟩ := hj'
          have hin : tensorLeftSlice ψ (f j) ∈ W j := by
            suffices ∀ y : TensorProduct K (W j) B,
                tensorLeftSlice ψ (LinearMap.rTensor B (W j).subtype y) ∈ W j from
              hyj ▸ this yj
            intro y
            induction y using TensorProduct.inductionOn with
            | tmul u w => simp [tensorLeftSlice_tmul, (W j).smul_mem _ u.2]
            | add a b ha hb => rw [map_add, map_add]; exact (W j).add_mem ha hb
          exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hji hin)
      exact (Submodule.disjoint_def.1 (hW_disj i) _ h1 h2)
    let bA := Module.finBasis K A
    let bB := Module.finBasis K B
    let bAB := bA.tensorProduct bB
    rw [← bAB.repr.map_eq_zero_iff]
    ext ik
    rcases ik with ⟨i₀, k₀⟩
    have hcomp : tensorEval (bA.coord i₀) (bB.coord k₀) =
        (bA.coord i₀).comp (tensorLeftSlice (bB.coord k₀)) := by
      refine TensorProduct.ext' fun u w => ?_
      simp [tensorEval_tmul, tensorLeftSlice_tmul, map_smul, smul_eq_mul, mul_comm]
    have hrepr : bAB.repr (LinearMap.rTensor B (W i).subtype yi) (i₀, k₀) =
        tensorEval (bA.coord i₀) (bB.coord k₀) (LinearMap.rTensor B (W i).subtype yi) := by
      clear hslice0 hxj
      induction yi using TensorProduct.inductionOn with
      | tmul u w =>
        rw [LinearMap.rTensor_tmul, tensorEval_tmul]
        dsimp only [bAB]
        rw [Module.Basis.tensorProduct_repr_tmul_apply]
        simp [Module.Basis.coord_apply, smul_eq_mul]
        try ring
      | add a b ha hb => simp [map_add, ha, hb]
    rw [hrepr, hcomp, LinearMap.comp_apply, hslice0 (bB.coord k₀), map_zero]
    rfl
  have hWt_perm : ∀ g ∈ G_ext, ∃ τ : Perm (Fin l), ∀ i, g '' (Wt i : Set _) = (Wt (τ i) : Set _) := by
    intro g hg
    obtain ⟨σ, gA, gB, haA, hsA, haB, hsB, heq⟩ := ht.split g hg
    have hgA_mem : gA ∈ GammaL K A := ⟨σ, haA, hsA⟩
    have hgB_mem : gB ∈ GammaL K B := ⟨σ, haB, hsB⟩
    have hproj := hcompat ⟨g, hg⟩ σ gA gB hgA_mem hgB_mem heq
    have hp_mem : projPerm ⟨gA, hgA_mem⟩ ∈ H_A := by
      rw [← hproj]
      exact ⟨πA ⟨g, hg⟩, MonoidHom.mem_range.2 ⟨⟨g, hg⟩, rfl⟩, rfl⟩
    have hgA_in_GA : gA ∈ G_A := by
      refine ⟨⟨gA, hgA_mem⟩, ?_, rfl⟩
      change (projHom K A) ⟨gA, hgA_mem⟩ ∈ H_A
      simpa [projHom] using hp_mem
    obtain ⟨τ, hτ⟩ := hW_perm gA hgA_in_GA
    refine ⟨τ, fun i => ?_⟩
    have hgA_map : ∀ i₀ u, u ∈ W i₀ → gA u ∈ W (τ i₀) := fun i₀ u hu =>
      (Set.ext_iff.1 (hτ i₀) (gA u)).1 ⟨u, hu, rfl⟩
    have hgA_inv_map : ∀ u ∈ W (τ i), gA⁻¹ u ∈ W i := fun u hu => by
      obtain ⟨u', hu', hu'eq⟩ := (Set.ext_iff.1 (hτ i) u).2 hu
      have hgAu : gA⁻¹ (gA u') = u' := by rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
      rwa [← hu'eq, hgAu]
    have hg_img : ∀ i₀ x, x ∈ Wt i₀ → g x ∈ Wt (τ i₀) := by
      rintro i₀ _ ⟨y, rfl⟩
      have ⟨_, ha_g, _⟩ := ht.le_gammaL hg
      induction y using TensorProduct.inductionOn with
      | tmul u w =>
        change g (u.1 ⊗ₜ[K] w) ∈ Wt (τ i₀)
        rw [heq u.1 w]
        exact ⟨⟨gA u.1, hgA_map i₀ u.1 u.2⟩ ⊗ₜ[K] (gB w), rfl⟩
      | add y₁ y₂ hy₁ hy₂ => rw [map_add, ha_g]; exact (Wt _).add_mem hy₁ hy₂
    have hginv_img : ∀ x ∈ Wt (τ i), g⁻¹ x ∈ Wt i := by
      rintro _ ⟨y, rfl⟩
      have hginv := ht.le_gammaL (G_ext.inv_mem hg)
      have ⟨_, ha_gi, _⟩ := hginv
      have heq_inv : ∀ (u : A) (w : B), (g⁻¹ : Perm _) (u ⊗ₜ[K] w) = (gA⁻¹ u) ⊗ₜ[K] (gB⁻¹ w) :=
        fun u w => g.injective (by simp [heq])
      induction y using TensorProduct.inductionOn with
      | tmul u w =>
        change g⁻¹ (u.1 ⊗ₜ[K] w) ∈ Wt i
        rw [heq_inv u.1 w]
        exact ⟨⟨gA⁻¹ u.1, hgA_inv_map u.1 u.2⟩ ⊗ₜ[K] (gB⁻¹ w), rfl⟩
      | add y₁ y₂ hy₁ hy₂ => rw [map_add, ha_gi]; exact (Wt _).add_mem hy₁ hy₂
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hg_img i y hy
    · intro hx; exact ⟨g⁻¹ x, hginv_img x hx, by simp⟩
  refine ⟨l, W₀, hl, ?_, ?_, ?_, ?_⟩
  · intro i
    simp_rw [Submodule.ne_bot_iff] at hWt_ne ⊢
    obtain ⟨x, hxW, hx0⟩ := hWt_ne i
    exact ⟨ι.symm x, by change ι (ι.symm x) ∈ Wt i; simpa using hxW,
      fun h => hx0 (ι.symm.injective (h.trans ι.symm.map_zero.symm))⟩
  · rw [Submodule.eq_top_iff']
    intro x
    have hx_sup : ι x ∈ iSup Wt := hWt_sup ▸ Submodule.mem_top
    rw [Submodule.mem_iSup_iff_exists_finsupp] at hx_sup
    obtain ⟨f, hf, hfeq⟩ := hx_sup
    have hx_eq : x = f.sum fun i v => ι.symm v := by
      apply ι.injective
      rw [map_finsuppSum]
      convert hfeq.symm using 2
      simp
    rw [hx_eq]
    refine Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ?_
    change ι (ι.symm (f i)) ∈ Wt i
    simpa using hf i
  · intro i
    rw [Submodule.disjoint_def]
    intro x hxi hxj
    have h1 : ι x ∈ Wt i := hxi
    have h2 : ι x ∈ ⨆ j ≠ i, Wt j := by
      rw [Submodule.mem_iSup_iff_exists_finsupp] at hxj
      obtain ⟨f, hf, hfeq⟩ := hxj
      have hι : ι x = f.sum fun j v => ι v := by
        rw [← hfeq, map_finsuppSum]
      rw [hι]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases hji : j = i
      · subst hji
        have hfj : f j = 0 := by simpa using hf j
        change ι (f j) ∈ _
        rw [hfj, map_zero]; exact Submodule.zero_mem _
      · have hj' : f j ∈ W₀ j := by simpa [hji] using hf j
        exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hji hj')
    have h0 := (Submodule.disjoint_def.1 (hWt_disj i) (ι x) h1 h2)
    exact ι.injective (h0.trans ι.map_zero.symm)
  · intro g hg
    obtain ⟨τ, hτ⟩ := hWt_perm (permCongrHom ι.toEquiv g) ⟨g, hg, rfl⟩
    refine ⟨τ, fun i => ?_⟩
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change ι (g y) ∈ Wt (τ i)
      have h' : (permCongrHom ι.toEquiv g) (ι y) ∈ Wt (τ i) :=
        (Set.ext_iff.1 (hτ i) _).1 ⟨ι y, hy, rfl⟩
      simpa [permCongrHom] using h'
    · intro hx
      refine ⟨g⁻¹ x, ?_, by simp⟩
      change ι (g⁻¹ x) ∈ Wt i
      have h' : (permCongrHom ι.toEquiv g)⁻¹ (ι x) ∈ Wt i := by
        have hx' : ι x ∈ (permCongrHom ι.toEquiv g) '' (Wt i : Set _) :=
          (Set.ext_iff.1 (hτ i) (ι x)).2 hx
        obtain ⟨z, hz, hzeq⟩ := hx'
        have : (permCongrHom ι.toEquiv g)⁻¹ (ι x) = z := by
          apply (permCongrHom ι.toEquiv g).injective
          rw [← hzeq, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
        rwa [this]
      rw [← map_inv (permCongrHom ι.toEquiv)] at h'
      have h_eq : (permCongrHom ι.toEquiv g⁻¹) (ι x) = ι (g⁻¹ x) := by simp [permCongrHom]
      rwa [h_eq] at h'

private lemma perm_left_tensor_inj {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [Module.Finite K B] [Nontrivial B]
    {X : Subgroup (Perm A)} (f' : X → Perm (TensorProduct K A B))
    (hf' : ∀ (g : X) (u : A) (w : B), f' g (u ⊗ₜ[K] w) = ((g : Perm A) u) ⊗ₜ[K] w) :
    Function.Injective f' := by
  intro x₁ x₂ h
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : B)
  obtain ⟨ψ₀, hψ₀⟩ := exists_dual_ne_zero (K := K) hw₀
  let φ : Module.Dual K B := (ψ₀ w₀)⁻¹ • ψ₀
  have hφ1 : φ w₀ = 1 := by simp [φ, inv_mul_cancel₀ hψ₀]
  apply Subtype.ext; apply Equiv.ext; intro u
  have heq := congrArg (fun p : Perm (TensorProduct K A B) => tensorLeftSlice φ (p (u ⊗ₜ[K] w₀))) h
  rw [hf', hf', tensorLeftSlice_tmul, tensorLeftSlice_tmul, hφ1, one_smul, one_smul] at heq
  exact heq

private lemma perm_left_tensor_surj_eq {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] {G_ext : Subgroup (Perm (TensorProduct K A B))}
    (hle : G_ext ≤ GammaL K (TensorProduct K A B))
    {X : Subgroup (Perm A)} {Xtilde : Subgroup (Perm (TensorProduct K A B))}
    (hXtilde_le : Xtilde ≤ G_ext) (ψ : X →* Xtilde)
    (hψ_act : ∀ (g : X) (u : A) (w : B), (ψ g : Perm _) (u ⊗ₜ[K] w) = ((g : Perm A) u) ⊗ₜ[K] w)
    (x : X) (y : Xtilde)
    (hy : ∀ (u : A) (w : B), (y : Perm _) (u ⊗ₜ[K] w) = ((x : Perm A) u) ⊗ₜ[K] w) :
    ψ x = y :=
  Subtype.ext (perm_eq_of_tmul_eq (hle (hXtilde_le (ψ x).2)) (hle (hXtilde_le y.2))
    fun u w => (hψ_act x u w).trans (hy u w).symm)

private lemma lift_X_range_aux {p m f d b_ext : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd : 3 ≤ d)
    (hb : 1 ≤ b_ext) {G₀ : Subgroup (Perm (Fin m → ZMod p))}
    (ι : (Fin m → ZMod p) ≃+
      TensorProduct (GaloisField p f) (Fin d → GaloisField p f) (Fin b_ext → GaloisField p f))
    (ht : IsTensorSemilinear (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    [Nontrivial (Fin d → GaloisField p f)] [Nontrivial (Fin b_ext → GaloisField p f)]
    (hbd : b_ext ≤ d)
    (πA : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →* PGammaL (GaloisField p f) (Fin d → GaloisField p f))
    (πB : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →* PGammaL (GaloisField p f) (Fin b_ext → GaloisField p f))
    (hcompat : ∀ (g : G₀.map (permCongrHom ι.toEquiv).toMonoidHom)
      (σ : GaloisField p f ≃+* GaloisField p f)
      (gA : Perm (Fin d → GaloisField p f)) (gB : Perm (Fin b_ext → GaloisField p f))
      (hgA : gA ∈ GammaL (GaloisField p f) (Fin d → GaloisField p f))
      (hgB : gB ∈ GammaL (GaloisField p f) (Fin b_ext → GaloisField p f)),
      (∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField p f] w) = (gA u) ⊗ₜ[GaloisField p f] (gB w)) →
      (πA g : Perm (ℙ (GaloisField p f) (Fin d → GaloisField p f))) = projPerm ⟨gA, hgA⟩ ∧
      (πB g : Perm (ℙ (GaloisField p f) (Fin b_ext → GaloisField p f))) = projPerm ⟨gB, hgB⟩)
    (hBig : (p ^ f) ^ (8 * d * b_ext) < Nat.card (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    {X : Subgroup (Perm (Fin d → GaloisField p f))}
    (hX_GA : X ≤ ((πA.range.map (PGammaL _ _).subtype).comap
      (projHom (GaloisField p f) (Fin d → GaloisField p f))).map (GammaL _ _).subtype)
    (hX_SL : X ≤ SLV (GaloisField p f) (Fin d → GaloisField p f))
    (hX_norm : (X.subgroupOf (((πA.range.map (PGammaL _ _).subtype).comap
      (projHom (GaloisField p f) (Fin d → GaloisField p f))).map (GammaL _ _).subtype)).Normal)
    (hX_perf : ⁅X, X⁆ = X)
    (hX_simp : IsSimpleGroup ((X.subgroupOf (GammaL (GaloisField p f) (Fin d → GaloisField p f))).map
      (projHom (GaloisField p f) (Fin d → GaloisField p f))))
    (hX_idx : Nat.card (((πA.range.map (PGammaL _ _).subtype).comap
      (projHom (GaloisField p f) (Fin d → GaloisField p f))).map (GammaL _ _).subtype) <
      (p ^ f) ^ 6 * Nat.card ((X.subgroupOf (GammaL (GaloisField p f) (Fin d → GaloisField p f))).map
        (projHom (GaloisField p f) (Fin d → GaloisField p f)))) :
    ∃ (K_B_lin : Subgroup (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
      (μ : K_B_lin →* Perm (Fin d → GaloisField p f)),
      (∀ (g : K_B_lin) (u : Fin d → GaloisField p f) (w : Fin b_ext → GaloisField p f),
        ((g : G₀.map (permCongrHom ι.toEquiv).toMonoidHom) : Perm _) (u ⊗ₜ[GaloisField p f] w) =
          (μ g u) ⊗ₜ[GaloisField p f] w) ∧
      Function.Injective μ ∧ X ≤ μ.range := by
  classical
  let K := GaloisField p f
  let A := Fin d → K
  let B := Fin b_ext → K
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Nontrivial A := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  let _ : Nontrivial B := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  let G_ext := G₀.map (permCongrHom ι.toEquiv).toMonoidHom
  let H_A := πA.range.map (PGammaL K A).subtype
  let G_A := (H_A.comap (projHom K A)).map (GammaL K A).subtype
  let H_X := (X.subgroupOf (GammaL K A)).map (projHom K A)
  have hX_gam : X ≤ GammaL K A := hX_SL.trans ((SLV_le_GLV K A).trans (GLV_le_GammaL K A))
  have hX_proj_le : H_X ≤ H_A := by
    rintro p ⟨⟨g, hg⟩, hgX, rfl⟩
    have hg_GA := hX_GA hgX
    rcases hg_GA with ⟨⟨g', hg'⟩, hg'com, hg'eq⟩
    have : g = g' := by subst hg'eq; rfl
    subst this
    exact hg'com
  have hB_bound : Nat.card (PGammaL K B) < Nat.card H_X := by
    have hq2 : 2 ≤ p ^ f := by
      have hp2 := (Fact.out : p.Prime).two_le
      calc 2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ f := Nat.pow_le_pow_right (by omega) hf
    have hGA_card : Nat.card G_ext ≤ Nat.card G_A * Nat.card (PGammaL K B) :=
      isTensor_card_le (K := K) (A := A) (B := B) (by rw [Module.finrank_fin_fun]; omega)
        ht πA πB hcompat
    by_cases hb1 : b_ext = 1
    · subst hb1
      have h1 : Nat.card (PGammaL K B) = 1 := card_PGammaL_finOne
      rw [h1]
      have hHX_gt1 : 1 < Nat.card H_X := by
        letI : Fintype H_X := Fintype.ofFinite H_X
        haveI _instSimp : IsSimpleGroup H_X := hX_simp
        have hnt : Nontrivial H_X := inferInstance
        have h1lt := Fintype.one_lt_card_iff_nontrivial.2 hnt
        rwa [← Nat.card_eq_fintype_card] at h1lt
      exact hHX_gt1
    · have hb2 : 2 ≤ b_ext := by omega
      have hPG : Nat.card (PGammaL K B) < (p ^ f) ^ (b_ext * b_ext) :=
        card_PGammaL_lt_pow (p := p) (f := f) (d := b_ext) hf hb2
      have hpow_le : (p ^ f) ^ 6 * (Nat.card (PGammaL K B) * Nat.card (PGammaL K B)) ≤
          (p ^ f) ^ (8 * d * b_ext) := by
        have h1 : Nat.card (PGammaL K B) * Nat.card (PGammaL K B) ≤
            (p ^ f) ^ (b_ext * b_ext) * (p ^ f) ^ (b_ext * b_ext) :=
          Nat.mul_le_mul hPG.le hPG.le
        have hexp : 6 + (b_ext * b_ext + b_ext * b_ext) ≤ 8 * d * b_ext := by
          have : b_ext * b_ext ≤ d * b_ext := Nat.mul_le_mul_right b_ext hbd
          have : 6 ≤ 6 * d * b_ext := by nlinarith
          nlinarith
        calc (p ^ f) ^ 6 * (Nat.card (PGammaL K B) * Nat.card (PGammaL K B))
            ≤ (p ^ f) ^ 6 * ((p ^ f) ^ (b_ext * b_ext) * (p ^ f) ^ (b_ext * b_ext)) :=
              Nat.mul_le_mul_left _ h1
          _ = (p ^ f) ^ (6 + (b_ext * b_ext + b_ext * b_ext)) := by rw [← pow_add, ← pow_add]
          _ ≤ (p ^ f) ^ (8 * d * b_ext) := Nat.pow_le_pow_right (by omega) hexp
      have hmul : (p ^ f) ^ 6 * Nat.card (PGammaL K B) * Nat.card (PGammaL K B) <
          (p ^ f) ^ 6 * Nat.card (PGammaL K B) * Nat.card H_X := by
        calc (p ^ f) ^ 6 * Nat.card (PGammaL K B) * Nat.card (PGammaL K B)
            = (p ^ f) ^ 6 * (Nat.card (PGammaL K B) * Nat.card (PGammaL K B)) := by ring
          _ ≤ (p ^ f) ^ (8 * d * b_ext) := hpow_le
          _ < Nat.card G_ext := hBig
          _ ≤ Nat.card G_A * Nat.card (PGammaL K B) := hGA_card
          _ < ((p ^ f) ^ 6 * Nat.card H_X) * Nat.card (PGammaL K B) :=
              Nat.mul_lt_mul_of_pos_right hX_idx Nat.card_pos
          _ = (p ^ f) ^ 6 * Nat.card (PGammaL K B) * Nat.card H_X := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
  let K_B := πB.ker
  let H_AK : Subgroup (Perm (ℙ K A)) := (K_B.map πA).map (PGammaL K A).subtype
  have hH_AK_norm : (H_AK.subgroupOf H_A).Normal := by
    have hKB_norm : K_B.Normal := MonoidHom.normal_ker πB
    refine ⟨fun ⟨x, hxA⟩ hxAK ⟨y, hyA⟩ => ?_⟩
    change y * x * y⁻¹ ∈ H_AK
    obtain ⟨xk, ⟨k, hkB, rfl⟩, rfl⟩ := hxAK
    obtain ⟨yk, ⟨g, rfl⟩, hyk⟩ := hyA
    have hyeq : y = (πA g : Perm (ℙ K A)) := hyk.symm
    rw [hyeq]
    refine ⟨πA (g * k * g⁻¹), ⟨g * k * g⁻¹, hKB_norm.conj_mem k hkB g, rfl⟩, ?_⟩
    simp only [Subgroup.coe_subtype, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv]
  have hHA_idx : Nat.card (H_A ⧸ H_AK.subgroupOf H_A) ≤ Nat.card (PGammaL K B) := by
    let ψ_B : H_A → PGammaL K B := fun p =>
      πB (Classical.choose (show ∃ g : G_ext, (πA g : Perm (ℙ K A)) = p.1 by
        obtain ⟨y, ⟨g, rfl⟩, hy⟩ := p.2
        exact ⟨g, hy⟩))
    refine Nat.card_le_card_of_injective (fun q => ψ_B (Quotient.out q)) ?_
    intro q₁ q₂ h
    have h1 := Classical.choose_spec (show ∃ g : G_ext, (πA g : Perm (ℙ K A)) = (Quotient.out q₁).1 by
      obtain ⟨y, ⟨g, rfl⟩, hy⟩ := (Quotient.out q₁).2; exact ⟨g, hy⟩)
    have h2 := Classical.choose_spec (show ∃ g : G_ext, (πA g : Perm (ℙ K A)) = (Quotient.out q₂).1 by
      obtain ⟨y, ⟨g, rfl⟩, hy⟩ := (Quotient.out q₂).2; exact ⟨g, hy⟩)
    let g₁ := Classical.choose (show ∃ g : G_ext, (πA g : Perm (ℙ K A)) = (Quotient.out q₁).1 by
      obtain ⟨y, ⟨g, rfl⟩, hy⟩ := (Quotient.out q₁).2; exact ⟨g, hy⟩)
    let g₂ := Classical.choose (show ∃ g : G_ext, (πA g : Perm (ℙ K A)) = (Quotient.out q₂).1 by
      obtain ⟨y, ⟨g, rfl⟩, hy⟩ := (Quotient.out q₂).2; exact ⟨g, hy⟩)
    have hB12 : g₁⁻¹ * g₂ ∈ K_B := by
      rw [MonoidHom.mem_ker, map_mul, map_inv]
      change (πB g₁)⁻¹ * πB g₂ = 1
      have : πB g₁ = πB g₂ := by dsimp only [ψ_B] at h; exact h
      rw [this, inv_mul_cancel]
    have hA12 : (Quotient.out q₁)⁻¹ * Quotient.out q₂ ∈ H_AK.subgroupOf H_A := by
      change (Quotient.out q₁).1⁻¹ * (Quotient.out q₂).1 ∈ H_AK
      refine ⟨πA (g₁⁻¹ * g₂), ⟨g₁⁻¹ * g₂, hB12, rfl⟩, ?_⟩
      simp only [Subgroup.coe_subtype, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv]
      rw [h1, h2]
    calc q₁ = ⟦Quotient.out q₁⟧ := (Quotient.out_eq q₁).symm
      _ = ⟦Quotient.out q₂⟧ := Quotient.sound ((QuotientGroup.leftRel_apply).2 hA12)
      _ = q₂ := Quotient.out_eq q₂
  have hHX_le_HAK : H_X ≤ H_AK := by
    let N_int : Subgroup H_X := (H_AK ⊓ H_X).subgroupOf H_X
    have hN_int_norm : N_int.Normal := by
      refine ⟨fun ⟨x, hx⟩ hnx ⟨y, hy⟩ => ?_⟩
      change y * x * y⁻¹ ∈ H_AK ⊓ H_X
      refine ⟨?_, H_X.mul_mem (H_X.mul_mem hy hx) (H_X.inv_mem hy)⟩
      have hm := hH_AK_norm.conj_mem ⟨x, hX_proj_le hx⟩ hnx.1 ⟨y, hX_proj_le hy⟩
      exact hm
    rcases (haveI _instSimp : IsSimpleGroup H_X := hX_simp; hN_int_norm.eq_bot_or_eq_top) with hbot | htop
    · exfalso
      have hcard_int : Nat.card (H_X ⧸ N_int) = Nat.card H_X := by
        have hkm := Subgroup.card_eq_card_quotient_mul_card_subgroup N_int
        have hc1 : Nat.card N_int = 1 := by
          rw [hbot]
          exact Nat.card_eq_one_iff_unique.2
            ⟨⟨fun a b => Subtype.ext ((Subgroup.mem_bot.1 a.2).trans (Subgroup.mem_bot.1 b.2).symm)⟩,
              ⟨1⟩⟩
        rw [hc1, mul_one] at hkm
        exact hkm.symm
      have hinj_q : Nat.card (H_X ⧸ N_int) ≤ Nat.card (H_A ⧸ H_AK.subgroupOf H_A) := by
        refine Nat.card_le_card_of_injective
          (fun q => (⟦⟨(Quotient.out q).1, hX_proj_le (Quotient.out q).2⟩⟧ :
            H_A ⧸ H_AK.subgroupOf H_A)) ?_
        intro q₁ q₂ h
        rw [Quotient.eq] at h
        change (QuotientGroup.leftRel (H_AK.subgroupOf H_A)).r _ _ at h
        rw [QuotientGroup.leftRel_apply] at h
        have hmem_N : (Quotient.out q₁)⁻¹ * Quotient.out q₂ ∈ N_int := by
          change (Quotient.out q₁).1⁻¹ * (Quotient.out q₂).1 ∈ H_AK ⊓ H_X
          exact ⟨h, H_X.mul_mem (H_X.inv_mem (Quotient.out q₁).2) (Quotient.out q₂).2⟩
        calc q₁ = ⟦Quotient.out q₁⟧ := (Quotient.out_eq q₁).symm
          _ = ⟦Quotient.out q₂⟧ := Quotient.sound ((QuotientGroup.leftRel_apply).2 hmem_N)
          _ = q₂ := Quotient.out_eq q₂
      omega
    · intro x hx
      have hxN : (⟨x, hx⟩ : H_X) ∈ N_int := by rw [htop]; trivial
      exact hxN.1
  let K_B_lin : Subgroup G_ext :=
    { carrier := {g | g ∈ K_B ∧ ∃ gA ∈ GLV K A, ∀ (u : A) (w : B), (g : Perm _) (u ⊗ₜ[K] w) = (gA u) ⊗ₜ[K] w}
      one_mem' := ⟨K_B.one_mem, 1, (GLV K A).one_mem, fun _ _ => rfl⟩
      mul_mem' := by
        rintro g₁ g₂ ⟨hb₁, gA₁, hgl₁, h₁⟩ ⟨hb₂, gA₂, hgl₂, h₂⟩
        refine ⟨K_B.mul_mem hb₁ hb₂, gA₁ * gA₂, (GLV K A).mul_mem hgl₁ hgl₂, fun u w => ?_⟩
        change (g₁.1 * g₂.1) (u ⊗ₜ[K] w) = (gA₁ (gA₂ u)) ⊗ₜ[K] w
        rw [Perm.mul_apply, h₂, h₁]
      inv_mem' := by
        rintro g ⟨hb, gA, hgl, h⟩
        refine ⟨K_B.inv_mem hb, gA⁻¹, (GLV K A).inv_mem hgl, fun u w => ?_⟩
        exact g.1.injective (by simp [h]) }
  have hcomm_in_KBL : ⁅K_B, K_B⁆ ≤ K_B_lin := by
    rw [Subgroup.commutator_le]
    intro g₁ hg₁ g₂ hg₂
    refine ⟨K_B.mul_mem (K_B.mul_mem (K_B.mul_mem hg₁ hg₂) (K_B.inv_mem hg₁)) (K_B.inv_mem hg₂), ?_⟩
    let c_elem := ⁅g₁, g₂⁆
    have hc_GL : c_elem.1 ∈ GLV K (TensorProduct K A B) := by
      have hcomm := commutator_GammaL_le_GL (K := K) (V := TensorProduct K A B)
      rw [Subgroup.commutator_le] at hcomm
      exact hcomm ⟨g₁.1, ht.le_gammaL g₁.2⟩ trivial ⟨g₂.1, ht.le_gammaL g₂.2⟩ trivial
    obtain ⟨σ, gA, gB, haA, hsA, haB, hsB, heq⟩ := ht.split c_elem.1 c_elem.2
    have hgA : gA ∈ GammaL K A := ⟨σ, haA, hsA⟩
    have hgB : gB ∈ GammaL K B := ⟨σ, haB, hsB⟩
    have hσ_id : σ = RingEquiv.refl K := by
      ext k
      obtain ⟨L, hL⟩ := hc_GL
      obtain ⟨u₀, hu₀⟩ := exists_ne (0 : A)
      obtain ⟨w₀, hw₀⟩ := exists_ne (0 : B)
      have h1 : c_elem.1 (k • (u₀ ⊗ₜ[K] w₀)) = k • c_elem.1 (u₀ ⊗ₜ[K] w₀) := by
        rw [← hL]; exact L.map_smul k _
      have h2 : c_elem.1 (k • (u₀ ⊗ₜ[K] w₀)) = σ k • c_elem.1 (u₀ ⊗ₜ[K] w₀) := by
        rw [TensorProduct.smul_tmul', heq, hsA, ← TensorProduct.smul_tmul', ← heq]
      have hsub : (σ k - k) • c_elem.1 (u₀ ⊗ₜ[K] w₀) = 0 := by
        change (σ k - k) • (c_elem.1 : Perm (TensorProduct K A B)) (u₀ ⊗ₜ[K] w₀) = 0
        rw [sub_eq_add_neg, add_smul, neg_smul, ← h2, h1, add_neg_cancel]
      have hc_ne : c_elem.1 (u₀ ⊗ₜ[K] w₀) ≠ 0 := by
        rw [heq]
        exact tmul_ne_zero_of_ne_zero
          (fun h0 => hu₀ (gA.injective (h0.trans (GammaL_map_zero K A hgA).symm)))
          (fun h0 => hw₀ (gB.injective (h0.trans (GammaL_map_zero K B hgB).symm)))
      exact sub_eq_zero.1 ((smul_eq_zero.1 hsub).resolve_right hc_ne)
    have hgB_GL : gB ∈ GLV K B :=
      ⟨{ toLinearMap := { toFun := gB, map_add' := haB, map_smul' := fun k x => by rw [hsB, hσ_id]; rfl }
         invFun := gB.symm
         left_inv := gB.left_inv
         right_inv := gB.right_inv }, rfl⟩
    have hc_kerB : c_elem ∈ K_B := by
      dsimp only [c_elem]
      rw [MonoidHom.mem_ker, commutatorElement_def]
      simp only [map_mul, map_inv, MonoidHom.mem_ker.1 hg₁, MonoidHom.mem_ker.1 hg₂,
        inv_one, mul_one]
    have hcB : ∃ cB : Kˣ, ∀ w : B, gB w = (cB : K) • w := by
      by_cases hb2 : 2 ≤ Module.finrank K B
      · have hpB : (⟨gB, hgB⟩ : GammaL K B) ∈ (projHom K B).ker := by
          rw [MonoidHom.mem_ker]
          exact (hcompat c_elem σ gA gB hgA hgB heq).2.symm.trans (congrArg Subtype.val hc_kerB)
        rw [gammaL_ker_projHom_eq_scalars hb2] at hpB
        obtain ⟨cB, hcB⟩ := hpB
        exact ⟨cB, fun w => congrArg (fun z : GammaL K B => (z : Perm B) w) hcB.symm⟩
      · have hb1 : Module.finrank K B = 1 := by have : 0 < Module.finrank K B := Module.finrank_pos; omega
        obtain ⟨w₀, hw₀⟩ := exists_ne (0 : B)
        have hspan := Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hw₀).trans hb1.symm)
        obtain ⟨L, hL⟩ := hgB_GL
        have hgw : L w₀ ∈ Submodule.span K ({w₀} : Set B) := hspan ▸ Submodule.mem_top
        rw [Submodule.mem_span_singleton] at hgw
        obtain ⟨c, hc0⟩ := hgw
        have hc_ne : c ≠ 0 := by
          rintro rfl; rw [zero_smul] at hc0
          exact hw₀ (L.injective (hc0.symm.trans L.map_zero.symm))
        refine ⟨Units.mk0 c hc_ne, fun w => ?_⟩
        have hw_sp : w ∈ Submodule.span K ({w₀} : Set B) := hspan ▸ Submodule.mem_top
        rw [Submodule.mem_span_singleton] at hw_sp
        obtain ⟨t, rfl⟩ := hw_sp
        rw [← hL]; change L (t • w₀) = c • (t • w₀)
        rw [map_smul, ← hc0, smul_smul, smul_smul, mul_comm]
    obtain ⟨cB, hgB_sc⟩ := hcB
    let L_A : A ≃ₗ[K] A :=
      { toLinearMap := { toFun := gA, map_add' := haA, map_smul' := fun k x => by rw [hsA, hσ_id]; rfl }
        invFun := gA.symm
        left_inv := gA.left_inv
        right_inv := gA.right_inv }
    refine ⟨((cB : Kˣ) • L_A).toEquiv, ⟨(cB : Kˣ) • L_A, rfl⟩, fun u w => ?_⟩
    change (c_elem.1 : Perm (TensorProduct K A B)) (u ⊗ₜ[K] w) = ((cB : K) • gA u) ⊗ₜ[K] w
    rw [heq u w, hgB_sc w, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
  have huniqA : ∀ (g : G_ext) (gA₁ gA₂ : Perm A), gA₁ ∈ GammaL K A → gA₂ ∈ GammaL K A →
      (∀ u w, ((g : Perm (TensorProduct K A B))) (u ⊗ₜ[K] w) = (gA₁ u) ⊗ₜ[K] w) →
      (∀ u w, ((g : Perm (TensorProduct K A B))) (u ⊗ₜ[K] w) = (gA₂ u) ⊗ₜ[K] w) → gA₁ = gA₂ := by
    intro g gA₁ gA₂ _ _ h₁ h₂
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : B)
    obtain ⟨ψ₀, hψ₀⟩ := exists_dual_ne_zero (K := K) hw₀
    let ψ : Module.Dual K B := (ψ₀ w₀)⁻¹ • ψ₀
    have hψ1 : ψ w₀ = 1 := by simp [ψ, inv_mul_cancel₀ hψ₀]
    apply Equiv.ext; intro u
    have h := congrArg (tensorLeftSlice ψ) ((h₁ u w₀).symm.trans (h₂ u w₀))
    rw [tensorLeftSlice_tmul, tensorLeftSlice_tmul, hψ1, one_smul, one_smul] at h
    exact h
  let μ : K_B_lin →* Perm A :=
    { toFun := fun g => Classical.choose g.2.2
      map_one' := by
        have h1 := (Classical.choose_spec (1 : K_B_lin).2.2).2
        exact huniqA 1 _ 1 (GLV_le_GammaL K A (Classical.choose_spec (1 : K_B_lin).2.2).1)
          (GammaL K A).one_mem h1 (fun _ _ => rfl)
      map_mul' := fun g₁ g₂ => by
        have h12 := (Classical.choose_spec (g₁ * g₂).2.2).2
        have h1 := (Classical.choose_spec g₁.2.2).2
        have h2 := (Classical.choose_spec g₂.2.2).2
        have hgl12 := (GLV K A).mul_mem (Classical.choose_spec g₁.2.2).1 (Classical.choose_spec g₂.2.2).1
        exact huniqA (g₁ * g₂).1 _ _ (GLV_le_GammaL K A (Classical.choose_spec (g₁ * g₂).2.2).1)
          (GLV_le_GammaL K A hgl12) h12 (fun u w => by
            change ((g₁.1.1 : Perm _) * (g₂.1.1 : Perm _)) (u ⊗ₜ[K] w) = _
            rw [Perm.mul_apply, h2, h1]; rfl) }
  have hμ_spec : ∀ (g : K_B_lin) (u : A) (w : B),
      ((g : G_ext) : Perm _) (u ⊗ₜ[K] w) = (μ g u) ⊗ₜ[K] w :=
    fun g => (Classical.choose_spec g.2.2).2
  have hμ_inj : Function.Injective μ := by
    intro g₁ g₂ h
    apply Subtype.ext; apply Subtype.ext
    refine perm_eq_of_tmul_eq (ht.le_gammaL g₁.1.2) (ht.le_gammaL g₂.1.2) (fun u w => ?_)
    rw [hμ_spec g₁ u w, hμ_spec g₂ u w, h]
  have hX_in_range : X ≤ μ.range := by
    have hHX_perf : ⁅H_X, H_X⁆ = H_X := by
      refine le_antisymm (Subgroup.commutator_le.2 fun a ha b hb =>
        H_X.mul_mem (H_X.mul_mem (H_X.mul_mem ha hb) (H_X.inv_mem ha)) (H_X.inv_mem hb)) ?_
      have h1 : H_X = (⁅X, X⁆.subgroupOf (GammaL K A)).map (projHom K A) := by rw [hX_perf]
      conv_lhs => rw [h1]
      rintro p ⟨⟨x, hx⟩, hxC, rfl⟩
      have hcomm : (⟨x, hx⟩ : GammaL K A) ∈ ⁅X.subgroupOf (GammaL K A), X.subgroupOf (GammaL K A)⁆ := by
        suffices ∀ z, z ∈ ⁅X, X⁆ → ∀ hz : z ∈ GammaL K A,
            (⟨z, hz⟩ : GammaL K A) ∈ ⁅X.subgroupOf (GammaL K A), X.subgroupOf (GammaL K A)⁆ from
          this x hxC hx
        intro z hz
        induction hz using Subgroup.closure_induction with
        | mem y hy =>
          obtain ⟨a, ha, b, hb, rfl⟩ := hy
          intro hab
          have heq : (⟨⁅a, b⁆, hab⟩ : GammaL K A) =
              ⁅(⟨a, hX_gam ha⟩ : GammaL K A), ⟨b, hX_gam hb⟩⁆ := by
            apply Subtype.ext; simp [commutatorElement_def]
          rw [heq]
          exact Subgroup.commutator_mem_commutator ha hb
        | one => intro h1; exact Subgroup.one_mem _
        | mul a b ha hb iha ihb =>
          have hcl := subgroup_commutator_self_le X
          intro hab
          have heq : (⟨a * b, hab⟩ : GammaL K A) = ⟨a, hX_gam (hcl ha)⟩ * ⟨b, hX_gam (hcl hb)⟩ :=
            Subtype.ext rfl
          rw [heq]; exact Subgroup.mul_mem _ (iha (hX_gam (hcl ha))) (ihb (hX_gam (hcl hb)))
        | inv a ha iha =>
          have hcl := subgroup_commutator_self_le X
          intro ha_inv
          have heq : (⟨a⁻¹, ha_inv⟩ : GammaL K A) = (⟨a, hX_gam (hcl ha)⟩)⁻¹ := Subtype.ext rfl
          rw [heq]; exact Subgroup.inv_mem _ (iha (hX_gam (hcl ha)))
      have hmap_comm : ⁅X.subgroupOf (GammaL K A), X.subgroupOf (GammaL K A)⁆.map
          (projHom K A) ≤ ⁅H_X, H_X⁆ := by
        rw [Subgroup.map_commutator]
      exact hmap_comm ⟨⟨x, hx⟩, hcomm, rfl⟩
    have hcomm_lift : ∀ x₁ x₂ : X, ∃ g : K_B_lin, ∃ c : Kˣ,
        ∀ u : A, μ g u = (c : K) • (⁅(x₁ : Perm A), (x₂ : Perm A)⁆ u) := by
      intro x₁ x₂
      have hp1 : projHom K A ⟨x₁.1, hX_gam x₁.2⟩ ∈ H_AK :=
        hHX_le_HAK ⟨⟨x₁.1, hX_gam x₁.2⟩, x₁.2, rfl⟩
      have hp2 : projHom K A ⟨x₂.1, hX_gam x₂.2⟩ ∈ H_AK :=
        hHX_le_HAK ⟨⟨x₂.1, hX_gam x₂.2⟩, x₂.2, rfl⟩
      obtain ⟨_, ⟨k₁, hk1B, rfl⟩, hpk1⟩ := hp1
      obtain ⟨_, ⟨k₂, hk2B, rfl⟩, hpk2⟩ := hp2
      have hcomm_mem : ⁅k₁, k₂⁆ ∈ K_B_lin :=
        hcomm_in_KBL (Subgroup.commutator_mem_commutator hk1B hk2B)
      let g_c : K_B_lin := ⟨⁅k₁, k₂⁆, hcomm_mem⟩
      have hfac : ∀ (k : G_ext) (x : X),
          (πA k : Perm (ℙ K A)) = projPerm ⟨x.1, hX_gam x.2⟩ →
          ∃ (c : Kˣ) (gA : Perm A) (gB : Perm B),
            (gB ∈ GammaL K B) ∧ (∀ u : A, gA u = (c : K) • x.1 u) ∧
            ∀ u w, (k : Perm _) (u ⊗ₜ[K] w) = (gA u) ⊗ₜ[K] (gB w) := by
        intro k x hpk
        obtain ⟨σ, gA, gB, haA, hsA, haB, hsB, heq⟩ := ht.split k.1 k.2
        have hgA : gA ∈ GammaL K A := ⟨σ, haA, hsA⟩
        have hgB : gB ∈ GammaL K B := ⟨σ, haB, hsB⟩
        have hproj := (hcompat k σ gA gB hgA hgB heq).1
        have hker : (⟨x.1, hX_gam x.2⟩⁻¹ * ⟨gA, hgA⟩ : GammaL K A) ∈ (projHom K A).ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv]
          change (projPerm ⟨x.1, hX_gam x.2⟩)⁻¹ * projPerm ⟨gA, hgA⟩ = 1
          rw [← hproj, hpk, inv_mul_cancel]
        rw [gammaL_ker_projHom_eq_scalars (by rw [Module.finrank_fin_fun]; omega)] at hker
        obtain ⟨c, hc⟩ := hker
        refine ⟨c, gA, gB, hgB, fun u => ?_, heq⟩
        have h1 : x.1⁻¹ (gA u) = (c : K) • u :=
          congrArg (fun z : GammaL K A => (z : Perm A) u) hc.symm
        have h2 : gA u = x.1 ((c : K) • u) := by
          have := congrArg x.1 h1
          rwa [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at this
        obtain ⟨Lx, hLx⟩ := SLV_le_GLV K A (hX_SL x.2)
        rw [h2, ← hLx]
        change Lx ((c : K) • u) = (c : K) • Lx u
        exact Lx.map_smul (c : K) u
      obtain ⟨c₁, gA₁, gB₁, hgB₁, hgA1_eq, heq1⟩ := hfac k₁ x₁ hpk1
      obtain ⟨c₂, gA₂, gB₂, hgB₂, hgA2_eq, heq2⟩ := hfac k₂ x₂ hpk2
      have heq_inv1 : ∀ u w, (k₁⁻¹ : G_ext).1 (u ⊗ₜ[K] w) = (gA₁⁻¹ u) ⊗ₜ[K] (gB₁⁻¹ w) :=
        fun u w => k₁.1.injective (by
          change k₁.1 ((k₁⁻¹ : G_ext).1 (u ⊗ₜ[K] w)) = k₁.1 ((gA₁⁻¹ u) ⊗ₜ[K] (gB₁⁻¹ w))
          rw [← Perm.mul_apply]
          have hm1 : (k₁ : Perm _) * (k₁⁻¹ : G_ext).1 = 1 := congrArg Subtype.val (mul_inv_cancel k₁)
          change (k₁.1 * (k₁⁻¹ : G_ext).1) (u ⊗ₜ[K] w) = _
          rw [hm1, Perm.one_apply, heq1, ← Perm.mul_apply, ← Perm.mul_apply,
            mul_inv_cancel, mul_inv_cancel, Perm.one_apply, Perm.one_apply])
      have heq_inv2 : ∀ u w, (k₂⁻¹ : G_ext).1 (u ⊗ₜ[K] w) = (gA₂⁻¹ u) ⊗ₜ[K] (gB₂⁻¹ w) :=
        fun u w => k₂.1.injective (by
          change k₂.1 ((k₂⁻¹ : G_ext).1 (u ⊗ₜ[K] w)) = k₂.1 ((gA₂⁻¹ u) ⊗ₜ[K] (gB₂⁻¹ w))
          rw [← Perm.mul_apply]
          have hm2 : (k₂ : Perm _) * (k₂⁻¹ : G_ext).1 = 1 := congrArg Subtype.val (mul_inv_cancel k₂)
          change (k₂.1 * (k₂⁻¹ : G_ext).1) (u ⊗ₜ[K] w) = _
          rw [hm2, Perm.one_apply, heq2, ← Perm.mul_apply, ← Perm.mul_apply,
            mul_inv_cancel, mul_inv_cancel, Perm.one_apply, Perm.one_apply])
      have hcomm_gA : ∀ u : A, (⁅gA₁, gA₂⁆ u) = ⁅(x₁ : Perm A), (x₂ : Perm A)⁆ u := by
        intro u
        have hinvA : ∀ (x : X) (c : Kˣ) (gA : Perm A), (∀ z, gA z = (c : K) • x.1 z) →
            ∀ z, gA⁻¹ z = (c : K)⁻¹ • x.1⁻¹ z := by
          intro x c gA hgA z
          obtain ⟨Lx, hLx⟩ := SLV_le_GLV K A (hX_SL x.2)
          apply gA.injective
          rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hgA]
          have hlin : x.1 ((c : K)⁻¹ • x.1⁻¹ z) = (c : K)⁻¹ • x.1 (x.1⁻¹ z) := by
            rw [← hLx]; exact Lx.map_smul _ _
          rw [hlin, smul_smul, mul_inv_cancel₀ c.ne_zero, one_smul, ← Perm.mul_apply,
            mul_inv_cancel, Perm.one_apply]
        have hlinX : ∀ (x : X) (c : K) (z : A), x.1 (c • z) = c • x.1 z := fun x c z => by
          obtain ⟨Lx, hLx⟩ := SLV_le_GLV K A (hX_SL x.2); rw [← hLx]; exact Lx.map_smul c z
        have hlinXi : ∀ (x : X) (c : K) (z : A), x.1⁻¹ (c • z) = c • x.1⁻¹ z := fun x c z => by
          obtain ⟨Lx, hLx⟩ := SLV_le_GLV K A (hX_SL x.2)
          have hinv : x.1⁻¹ = Lx.symm.toEquiv := by
            apply Equiv.ext; intro v
            exact x.1.injective (by
              change x.1 (x.1⁻¹ v) = x.1 (Lx.symm v)
              rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, ← hLx]
              exact (Lx.apply_symm_apply v).symm)
          rw [hinv]; exact Lx.symm.map_smul c z
        simp only [commutatorElement_def, Perm.mul_apply, hgA1_eq, hgA2_eq,
          hinvA x₁ c₁ gA₁ hgA1_eq, hinvA x₂ c₂ gA₂ hgA2_eq,
          hlinX, hlinXi, smul_smul, mul_assoc]
        have hsc : (c₁ : K) * ((c₂ : K) * ((c₁ : K)⁻¹ * (c₂ : K)⁻¹)) = 1 := by
          field_simp [c₁.ne_zero, c₂.ne_zero]
        rw [hsc, one_smul]
      obtain ⟨w₀, hw₀⟩ := exists_ne (0 : B)
      obtain ⟨ψ₀, hψ₀⟩ := exists_dual_ne_zero (K := K) hw₀
      let ψ : Module.Dual K B := (ψ₀ w₀)⁻¹ • ψ₀
      have hψ1 : ψ w₀ = 1 := by simp [ψ, inv_mul_cancel₀ hψ₀]
      have hμ_eq : ∀ u : A, μ g_c u = ψ (⁅gB₁, gB₂⁆ w₀) • ⁅(x₁ : Perm A), (x₂ : Perm A)⁆ u := by
        intro u
        have hleft := hμ_spec g_c u w₀
        have hright : ((g_c : G_ext) : Perm _) (u ⊗ₜ[K] w₀) =
            (⁅(x₁ : Perm A), (x₂ : Perm A)⁆ u) ⊗ₜ[K] (⁅gB₁, gB₂⁆ w₀) := by
          change (k₁.1 * k₂.1 * k₁⁻¹.1 * k₂⁻¹.1) (u ⊗ₜ[K] w₀) = _
          simp only [Perm.mul_apply, heq_inv2, heq_inv1, heq2, heq1]
          have heqA : gA₁ (gA₂ (gA₁⁻¹ (gA₂⁻¹ u))) = ⁅(x₁ : Perm A), (x₂ : Perm A)⁆ u := by
            rw [← hcomm_gA u]; rfl
          rw [heqA]; rfl
        have hs := congrArg (tensorLeftSlice ψ) (hleft.symm.trans hright)
        simpa [tensorLeftSlice_tmul, hψ1] using hs
      have hscal_ne : ψ (⁅gB₁, gB₂⁆ w₀) ≠ 0 := by
        intro h0
        obtain ⟨u₀, hu₀⟩ := exists_ne (0 : A)
        have hzu : μ g_c u₀ = 0 := by rw [hμ_eq u₀, h0, zero_smul]
        have hμ0 : μ g_c 0 = 0 := by
          obtain ⟨L, hL⟩ := (Classical.choose_spec g_c.2.2).1
          have hμeq : (L.toEquiv : Perm A) = μ g_c := hL
          rw [← hμeq]; exact L.map_zero
        exact hu₀ ((μ g_c).injective (hzu.trans hμ0.symm))
      exact ⟨g_c, Units.mk0 _ hscal_ne, hμ_eq⟩
    have hpre_X : ∀ x ∈ X, ∃ g : K_B_lin, ∃ c : Kˣ, ∀ u : A, μ g u = (c : K) • x u := by
      intro x hx
      have hxc : x ∈ ⁅X, X⁆ := by rw [hX_perf]; exact hx
      clear hx
      induction hxc using Subgroup.closure_induction with
      | mem y hy =>
        obtain ⟨a, ha, b, hb, rfl⟩ := hy
        exact hcomm_lift ⟨a, ha⟩ ⟨b, hb⟩
      | one => exact ⟨1, 1, fun u => by simp⟩
      | mul a b _ _ ha hb =>
        obtain ⟨ga, ca, hga⟩ := ha
        obtain ⟨gb, cb, hgb⟩ := hb
        refine ⟨ga * gb, ca * cb, fun u => ?_⟩
        obtain ⟨La, hLa⟩ := (Classical.choose_spec ga.2.2).1
        have hμa_lin : ∀ (k : K) v, (μ ga) (k • v) = k • (μ ga) v := fun k v => by
          have hμeq : (La.toEquiv : Perm A) = μ ga := hLa
          rw [← hμeq]; exact La.map_smul k v
        rw [map_mul, Perm.mul_apply, hgb, hμa_lin, hga, smul_smul, Units.val_mul, mul_comm (cb : K) (ca : K)]
        rfl
      | inv a _ ha =>
        obtain ⟨ga, ca, hga⟩ := ha
        refine ⟨ga⁻¹, ca⁻¹, fun u => ?_⟩
        obtain ⟨La, hLa⟩ := (Classical.choose_spec ga.2.2).1
        have hlin_a : ∀ (k : K) v, (μ ga) (k • v) = k • (μ ga) v := fun k v => by
          have hμeq : (La.toEquiv : Perm A) = μ ga := hLa
          rw [← hμeq]; exact La.map_smul k v
        rw [map_inv]
        apply (μ ga).injective
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, Units.val_inv_eq_inv_val,
          hlin_a, hga, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply,
          smul_smul, inv_mul_cancel₀ ca.ne_zero, one_smul]
    have hcomm_exact : ∀ x₁ x₂ : X, ⁅(x₁ : Perm A), (x₂ : Perm A)⁆ ∈ μ.range := by
      intro x₁ x₂
      obtain ⟨g₁, c₁, hg₁⟩ := hpre_X x₁.1 x₁.2
      obtain ⟨g₂, c₂, hg₂⟩ := hpre_X x₂.1 x₂.2
      refine ⟨⁅g₁, g₂⁆, ?_⟩
      apply Equiv.ext; intro u
      have hlinX : ∀ (x : X) (c : K) (z : A), x.1 (c • z) = c • x.1 z := fun x c z => by
        obtain ⟨Lx, hLx⟩ := SLV_le_GLV K A (hX_SL x.2); rw [← hLx]; exact Lx.map_smul c z
      have hlinXi : ∀ (x : X) (c : K) (z : A), x.1⁻¹ (c • z) = c • x.1⁻¹ z := fun x c z => by
        obtain ⟨Lx, hLx⟩ := SLV_le_GLV K A (hX_SL x.2)
        have hinv : x.1⁻¹ = Lx.symm.toEquiv := by
          apply Equiv.ext; intro v
          exact x.1.injective (by
            change x.1 (x.1⁻¹ v) = x.1 (Lx.symm v)
            rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, ← hLx]
            exact (Lx.apply_symm_apply v).symm)
        rw [hinv]; exact Lx.symm.map_smul c z
      have hgi1 : ∀ z, (μ g₁)⁻¹ z = (c₁ : K)⁻¹ • x₁.1⁻¹ z := fun z => (μ g₁).injective (by
        obtain ⟨L₁, hL₁⟩ := (Classical.choose_spec g₁.2.2).1
        have hlin : (μ g₁) ((c₁ : K)⁻¹ • x₁.1⁻¹ z) = (c₁ : K)⁻¹ • (μ g₁) (x₁.1⁻¹ z) := by
          have hμ1 : (L₁.toEquiv : Perm A) = μ g₁ := hL₁
          rw [← hμ1]; exact L₁.map_smul _ _
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hlin, hg₁, smul_smul,
          inv_mul_cancel₀ c₁.ne_zero, one_smul, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply])
      have hgi2 : ∀ z, (μ g₂)⁻¹ z = (c₂ : K)⁻¹ • x₂.1⁻¹ z := fun z => (μ g₂).injective (by
        obtain ⟨L₂, hL₂⟩ := (Classical.choose_spec g₂.2.2).1
        have hlin : (μ g₂) ((c₂ : K)⁻¹ • x₂.1⁻¹ z) = (c₂ : K)⁻¹ • (μ g₂) (x₂.1⁻¹ z) := by
          have hμ2 : (L₂.toEquiv : Perm A) = μ g₂ := hL₂
          rw [← hμ2]; exact L₂.map_smul _ _
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hlin, hg₂, smul_smul,
          inv_mul_cancel₀ c₂.ne_zero, one_smul, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply])
      simp only [commutatorElement_def, map_mul, map_inv, Perm.mul_apply,
        hg₁, hg₂, hgi1, hgi2, hlinX, hlinXi, smul_smul, mul_assoc]
      have hsc : (c₁ : K) * ((c₂ : K) * ((c₁ : K)⁻¹ * (c₂ : K)⁻¹)) = 1 := by
        field_simp [c₁.ne_zero, c₂.ne_zero]
      rw [hsc, one_smul]
    intro x hx
    have hxc : x ∈ ⁅X, X⁆ := by rw [hX_perf]; exact hx
    clear hx
    induction hxc using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hy
      exact hcomm_exact ⟨a, ha⟩ ⟨b, hb⟩
    | one => exact μ.range.one_mem
    | mul a b _ _ ha hb => exact μ.range.mul_mem ha hb
    | inv a _ ha => exact μ.range.inv_mem ha
  exact ⟨K_B_lin, μ, hμ_spec, hμ_inj, hX_in_range⟩

private lemma lift_X_to_F3 {p m f d b_ext : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd : 3 ≤ d)
    (hb : 1 ≤ b_ext) (hbd : b_ext ≤ d) (hmd : f * (d * b_ext) = m)
    {G₀ : Subgroup (Perm (Fin m → ZMod p))}
    (ι : (Fin m → ZMod p) ≃+
      TensorProduct (GaloisField p f) (Fin d → GaloisField p f) (Fin b_ext → GaloisField p f))
    (ht : IsTensorSemilinear (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    [Nontrivial (Fin d → GaloisField p f)] [Nontrivial (Fin b_ext → GaloisField p f)]
    (πA : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →* PGammaL (GaloisField p f) (Fin d → GaloisField p f))
    (πB : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →* PGammaL (GaloisField p f) (Fin b_ext → GaloisField p f))
    (hcompat : ∀ (g : G₀.map (permCongrHom ι.toEquiv).toMonoidHom)
      (σ : GaloisField p f ≃+* GaloisField p f)
      (gA : Perm (Fin d → GaloisField p f)) (gB : Perm (Fin b_ext → GaloisField p f))
      (hgA : gA ∈ GammaL (GaloisField p f) (Fin d → GaloisField p f))
      (hgB : gB ∈ GammaL (GaloisField p f) (Fin b_ext → GaloisField p f)),
      (∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField p f] w) = (gA u) ⊗ₜ[GaloisField p f] (gB w)) →
      (πA g : Perm (ℙ (GaloisField p f) (Fin d → GaloisField p f))) = projPerm ⟨gA, hgA⟩ ∧
      (πB g : Perm (ℙ (GaloisField p f) (Fin b_ext → GaloisField p f))) = projPerm ⟨gB, hgB⟩)
    (hBig : (p ^ f) ^ (8 * d * b_ext) < Nat.card (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    {X : Subgroup (Perm (Fin d → GaloisField p f))}
    (hX_GA : X ≤ ((πA.range.map (PGammaL _ _).subtype).comap
      (projHom (GaloisField p f) (Fin d → GaloisField p f))).map (GammaL _ _).subtype)
    (hX_SL : X ≤ SLV (GaloisField p f) (Fin d → GaloisField p f))
    (hX_norm : (X.subgroupOf (((πA.range.map (PGammaL _ _).subtype).comap
      (projHom (GaloisField p f) (Fin d → GaloisField p f))).map (GammaL _ _).subtype)).Normal)
    (hX_perf : ⁅X, X⁆ = X)
    (hX_simp : IsSimpleGroup ((X.subgroupOf (GammaL (GaloisField p f) (Fin d → GaloisField p f))).map
      (projHom (GaloisField p f) (Fin d → GaloisField p f))))
    (hX_idx : Nat.card (((πA.range.map (PGammaL _ _).subtype).comap
      (projHom (GaloisField p f) (Fin d → GaloisField p f))).map (GammaL _ _).subtype) <
      (p ^ f) ^ 6 * Nat.card ((X.subgroupOf (GammaL (GaloisField p f) (Fin d → GaloisField p f))).map
        (projHom (GaloisField p f) (Fin d → GaloisField p f))))
    (hX_witness :
      (∃ eA : (Fin d → GaloisField p f) ≃ₗ[GaloisField p f] (Fin d → GaloisField p f),
        IsClassicalMatrixGroup p f d (X.map (permCongrHom eA.toEquiv).toMonoidHom)) ∨
      (f = 1 ∧ ∃ c : ℕ, 5 ≤ c ∧ ((¬ p ∣ c ∧ d = c - 1) ∨ (p ∣ c ∧ d = c - 2)) ∧
        ∃ (φ : X ≃* alternatingGroup (Fin c))
          (eA : (Fin d → GaloisField p f) ≃ₗ[GaloisField p f] DeletedPermModule (GaloisField p f) c),
          ∀ (g : X) (u : Fin d → GaloisField p f),
            eA ((g : Perm _) u) =
              deletedPermLinear (GaloisField p f) c (φ g : Perm (Fin c)) (eA u))) :
    IsInF3 G₀ := by
  classical
  let K := GaloisField p f
  let A := Fin d → K
  let B := Fin b_ext → K
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Nontrivial A := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  let _ : Nontrivial B := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  let G_ext := G₀.map (permCongrHom ι.toEquiv).toMonoidHom
  let H_A := πA.range.map (PGammaL K A).subtype
  let G_A := (H_A.comap (projHom K A)).map (GammaL K A).subtype
  obtain ⟨K_B_lin, μ, hμ_spec, _, hX_in_range⟩ :=
    lift_X_range_aux hf hd hb ι ht hbd πA πB hcompat hBig hX_GA hX_SL hX_norm hX_perf hX_simp hX_idx
  let Xtilde : Subgroup (Perm (TensorProduct K A B)) :=
    ((X.comap μ).map K_B_lin.subtype).map G_ext.subtype
  have hXtilde_le : Xtilde ≤ G_ext := by
    rintro y ⟨g, -, rfl⟩; exact g.2
  have hXtilde_norm : (Xtilde.subgroupOf G_ext).Normal := by
    refine ⟨fun ⟨y, hyG⟩ hyX ⟨g, hgG⟩ => ?_⟩
    change g * y * g⁻¹ ∈ Xtilde
    obtain ⟨y', ⟨g_y, hg_y_mem, rfl⟩, rfl⟩ := hyX
    have hx_mem : μ g_y ∈ X := hg_y_mem
    obtain ⟨σ, gA, gB, haA, hsA, haB, hsB, heq⟩ := ht.split g hgG
    have hgA : gA ∈ GammaL K A := ⟨σ, haA, hsA⟩
    have hgB : gB ∈ GammaL K B := ⟨σ, haB, hsB⟩
    have hproj := (hcompat ⟨g, hgG⟩ σ gA gB hgA hgB heq).1
    have hgA_GA : gA ∈ G_A := by
      refine ⟨⟨gA, hgA⟩, ?_, rfl⟩
      change projPerm ⟨gA, hgA⟩ ∈ H_A
      rw [← hproj]
      exact ⟨πA ⟨g, hgG⟩, MonoidHom.mem_range.2 ⟨⟨g, hgG⟩, rfl⟩, rfl⟩
    have hconj_X : gA * μ g_y * gA⁻¹ ∈ X :=
      hX_norm.conj_mem ⟨μ g_y, hX_GA hx_mem⟩ hx_mem ⟨gA, hgA_GA⟩
    obtain ⟨g_c, hg_c⟩ := hX_in_range hconj_X
    have heq_conj : g * g_y.1.1 * g⁻¹ = g_c.1.1 := by
      refine perm_eq_of_tmul_eq
        (ht.le_gammaL (G_ext.mul_mem (G_ext.mul_mem hgG g_y.1.2) (G_ext.inv_mem hgG)))
        (ht.le_gammaL g_c.1.2) (fun u w => ?_)
      have heq_inv : ∀ u₀ w₀, (g⁻¹ : Perm _) (u₀ ⊗ₜ[K] w₀) = (gA⁻¹ u₀) ⊗ₜ[K] (gB⁻¹ w₀) :=
        fun u₀ w₀ => g.injective (by
          change (g * g⁻¹) (u₀ ⊗ₜ[K] w₀) = g ((gA⁻¹ u₀) ⊗ₜ[K] (gB⁻¹ w₀))
          rw [mul_inv_cancel, Perm.one_apply, heq (gA⁻¹ u₀) (gB⁻¹ w₀),
            ← Perm.mul_apply, ← Perm.mul_apply, mul_inv_cancel, mul_inv_cancel,
            Perm.one_apply, Perm.one_apply])
      rw [Perm.mul_apply, Perm.mul_apply, heq_inv u w, hμ_spec g_y, heq, hμ_spec g_c, hg_c]
      simp only [Perm.mul_apply, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
      change gA (μ g_y (gA⁻¹ u)) ⊗ₜ[K] w = (gA * μ g_y * gA⁻¹) u ⊗ₜ[K] w
      rfl
    change g * g_y.1.1 * g⁻¹ ∈ Xtilde
    rw [heq_conj]
    have hgc_mem : μ g_c ∈ X := by rw [hg_c]; exact hconj_X
    exact ⟨g_c.1, ⟨g_c, hgc_mem, rfl⟩, rfl⟩
  let ψ_fun : X → Xtilde := fun x =>
    ⟨(Classical.choose (hX_in_range x.2)).1.1,
      ⟨(Classical.choose (hX_in_range x.2)).1,
        ⟨Classical.choose (hX_in_range x.2),
          by change μ (Classical.choose (hX_in_range x.2)) ∈ X
             rw [Classical.choose_spec (hX_in_range x.2)]; exact x.2,
          rfl⟩, rfl⟩⟩
  have hψ_fun_act : ∀ (g : X) (u : A) (w : B),
      (ψ_fun g : Perm _) (u ⊗ₜ[K] w) = ((g : Perm A) u) ⊗ₜ[K] w := fun g u w => by
    change (Classical.choose (hX_in_range g.2)).1.1 (u ⊗ₜ[K] w) = _
    rw [hμ_spec, Classical.choose_spec (hX_in_range g.2)]
  have hψ_fun_one : ∀ u w, ((ψ_fun 1 : Xtilde) : Perm (TensorProduct K A B)) (u ⊗ₜ[K] w) =
      (1 : Perm (TensorProduct K A B)) (u ⊗ₜ[K] w) := fun u w => by
    rw [hψ_fun_act]; rfl
  have hψ_fun_mul : ∀ x₁ x₂ u w, ((ψ_fun (x₁ * x₂) : Xtilde) : Perm (TensorProduct K A B)) (u ⊗ₜ[K] w) =
      (((ψ_fun x₁ : Perm (TensorProduct K A B)) * (ψ_fun x₂ : Perm (TensorProduct K A B)))) (u ⊗ₜ[K] w) :=
    fun x₁ x₂ u w => by
      rw [hψ_fun_act, Perm.mul_apply, hψ_fun_act, hψ_fun_act]; rfl
  let ψ : X →* Xtilde :=
    { toFun := ψ_fun
      map_one' := by
        apply Subtype.ext
        exact perm_eq_of_tmul_eq (ht.le_gammaL (hXtilde_le (ψ_fun 1).2))
          (ht.le_gammaL G_ext.one_mem) hψ_fun_one
      map_mul' := fun x₁ x₂ => by
        apply Subtype.ext
        exact perm_eq_of_tmul_eq (ht.le_gammaL (hXtilde_le (ψ_fun (x₁ * x₂)).2))
          (ht.le_gammaL (G_ext.mul_mem (hXtilde_le (ψ_fun x₁).2) (hXtilde_le (ψ_fun x₂).2)))
          (hψ_fun_mul x₁ x₂) }
  have hψ_act : ∀ (g : X) (u : A) (w : B),
      (ψ g : Perm _) (u ⊗ₜ[K] w) = ((g : Perm A) u) ⊗ₜ[K] w := hψ_fun_act
  have hψ_bij : Function.Bijective ψ :=
    ⟨fun x₁ x₂ h => perm_left_tensor_inj (fun g => (ψ g : Perm (TensorProduct K A B))) hψ_act
       (show (fun g => (ψ g : Perm (TensorProduct K A B))) x₁ =
             (fun g => (ψ g : Perm (TensorProduct K A B))) x₂ from
         congrArg (fun z : Xtilde => (z : Perm (TensorProduct K A B))) h),
     by
      rintro ⟨_, ⟨_, ⟨g, hgX, rfl⟩, rfl⟩⟩
      exact ⟨⟨μ g, hgX⟩, perm_left_tensor_surj_eq ht.le_gammaL hXtilde_le ψ hψ_act
        ⟨μ g, hgX⟩ _ (fun u w => hμ_spec g u w)⟩⟩
  refine ⟨f, d, b_ext, hf, hd, hb, hmd, A, B, inferInstance, inferInstance, inferInstance,
    inferInstance, ι, Module.finrank_fin_fun K, Module.finrank_fin_fun K,
    ht.le_gammaL, X, ⟨Xtilde, hXtilde_le, hXtilde_norm, ψ, hψ_bij, hψ_act⟩, hX_witness⟩

/-! ### Part 3b: `fha_semilinear_aux` helpers (`C₆`, `C₇`, order lower bound, Class `S` on `DeletedPermModule`) -/

private lemma c6_fha_contradicts {p f d : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd8 : 8 ≤ d)
    {G_A : Subgroup (Perm (Fin d → GaloisField p f))}
    (hGA_le : G_A ≤ GammaL (GaloisField p f) (Fin d → GaloisField p f))
    (hC6 : IsAschbacherC6 p (K := GaloisField p f) d G_A)
    (hGA_big : (p ^ f) ^ (7 * d) < Nat.card G_A) : False := by
  obtain ⟨r, k, hr, _, hk, rfl, hcard_le, _⟩ :=
    card_le_of_isAschbacherC6 hf hGA_le hC6
  have h26 := c6_pow_bound hr.two_le hk (by omega)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ p ^ f := by
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ f := Nat.pow_le_pow_right (by omega) hf
  have hqpos : 0 < p ^ f := by omega
  have hf_lt : f < p ^ f := by
    have := le_prime_pow_sub_one hp2 hf
    omega
  have h2le : 2 ^ (6 * r ^ k) ≤ (p ^ f) ^ (6 * r ^ k) := Nat.pow_le_pow_left hq2 _
  have hsub_lt : p ^ f - 1 < p ^ f := by omega
  have hexp : 6 * r ^ k + 2 ≤ 7 * r ^ k := by omega
  have hbound : Nat.card G_A < (p ^ f) ^ (7 * r ^ k) := by
    calc Nat.card G_A
        ≤ f * (p ^ f - 1) * r ^ (4 * k * k + 2 * k) := hcard_le
      _ = f * (p ^ f - 1) * r ^ (4 * k ^ 2 + 2 * k) := by ring_nf
      _ ≤ f * (p ^ f - 1) * 2 ^ (6 * r ^ k) := Nat.mul_le_mul_left _ h26
      _ ≤ f * (p ^ f - 1) * (p ^ f) ^ (6 * r ^ k) := Nat.mul_le_mul_left _ h2le
      _ < (p ^ f) * (p ^ f) * (p ^ f) ^ (6 * r ^ k) := by
          refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hqpos _)
          calc f * (p ^ f - 1) ≤ (p ^ f) * (p ^ f - 1) := Nat.mul_le_mul_right _ hf_lt.le
            _ < (p ^ f) * (p ^ f) := Nat.mul_lt_mul_of_pos_left hsub_lt hqpos
      _ = (p ^ f) ^ (6 * r ^ k + 2) := by ring
      _ ≤ (p ^ f) ^ (7 * r ^ k) := Nat.pow_le_pow_right (by omega) hexp
  omega

private lemma c7_fha_contradicts {p f d : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd8 : 8 ≤ d)
    {G_A : Subgroup (Perm (Fin d → GaloisField p f))}
    (hGA_le : G_A ≤ GammaL (GaloisField p f) (Fin d → GaloisField p f))
    (hC7 : IsAschbacherC7 (K := GaloisField p f) d G_A)
    (hGA_big : (p ^ f) ^ (7 * d) < Nat.card G_A) : False := by
  obtain ⟨t, a₀, ht, ha₀, rfl, hcard_lt⟩ :=
    card_le_of_isAschbacherC7 hf hGA_le hC7
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ p ^ f := by
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ f := Nat.pow_le_pow_right (by omega) hf
  have hqpos : 0 < p ^ f := by omega
  have hf_lt : f < p ^ f := by
    have := le_prime_pow_sub_one hp2 hf
    omega
  have hfact : t.factorial ≤ 2 ^ 2 ^ t := factorial_le_two_pow_two_pow t
  have h2t_le : 2 ^ t ≤ a₀ ^ t := Nat.pow_le_pow_left ha₀ t
  have h2pow_le : 2 ^ 2 ^ t ≤ (p ^ f) ^ (a₀ ^ t) :=
    calc 2 ^ 2 ^ t ≤ 2 ^ (a₀ ^ t) := Nat.pow_le_pow_right (by omega) h2t_le
      _ ≤ (p ^ f) ^ (a₀ ^ t) := Nat.pow_le_pow_left hq2 _
  have hdim : t * (a₀ * a₀) ≤ 2 * a₀ ^ t := by
    simpa [sq] using c7_dim_bound ha₀ ht
  have hexp : 1 + a₀ ^ t + 2 * a₀ ^ t ≤ 7 * a₀ ^ t := by omega
  have hbound : Nat.card G_A < (p ^ f) ^ (7 * a₀ ^ t) := by
    calc Nat.card G_A
        < f * t.factorial * (p ^ f) ^ (t * (a₀ * a₀)) := hcard_lt
      _ ≤ (p ^ f) * (2 ^ 2 ^ t) * (p ^ f) ^ (2 * a₀ ^ t) := by
          refine Nat.mul_le_mul (Nat.mul_le_mul hf_lt.le hfact) ?_
          exact Nat.pow_le_pow_right (by omega) hdim
      _ ≤ (p ^ f) * (p ^ f) ^ (a₀ ^ t) * (p ^ f) ^ (2 * a₀ ^ t) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2pow_le)
      _ = (p ^ f) ^ (1 + a₀ ^ t + 2 * a₀ ^ t) := by ring
      _ ≤ (p ^ f) ^ (7 * a₀ ^ t) := Nat.pow_le_pow_right (by omega) hexp
  omega

private lemma tensor_card_GA_lower {p f d b_ext : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd2 : 2 ≤ d)
    (hb : 1 ≤ b_ext) (hbd : b_ext ≤ d)
    [Nontrivial (Fin d → GaloisField p f)] [Nontrivial (Fin b_ext → GaloisField p f)]
    {G_ext : Subgroup (Perm (TensorProduct (GaloisField p f) (Fin d → GaloisField p f)
      (Fin b_ext → GaloisField p f)))}
    (ht : IsTensorSemilinear G_ext)
    (hBig : (p ^ f) ^ (8 * d * b_ext) < Nat.card G_ext) :
    ∃ (πA : G_ext →* PGammaL (GaloisField p f) (Fin d → GaloisField p f))
      (πB : G_ext →* PGammaL (GaloisField p f) (Fin b_ext → GaloisField p f)),
      (∀ (g : G_ext) (_ : GaloisField p f ≃+* GaloisField p f)
        (gA : Perm (Fin d → GaloisField p f)) (gB : Perm (Fin b_ext → GaloisField p f))
        (hgA : gA ∈ GammaL (GaloisField p f) (Fin d → GaloisField p f))
        (hgB : gB ∈ GammaL (GaloisField p f) (Fin b_ext → GaloisField p f)),
        (∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField p f] w) = (gA u) ⊗ₜ[GaloisField p f] (gB w)) →
        (πA g : Perm (ℙ (GaloisField p f) (Fin d → GaloisField p f))) = projPerm ⟨gA, hgA⟩ ∧
        (πB g : Perm (ℙ (GaloisField p f) (Fin b_ext → GaloisField p f))) = projPerm ⟨gB, hgB⟩) ∧
      let H_A := πA.range.map (PGammaL (GaloisField p f) (Fin d → GaloisField p f)).subtype
      let G_A := (H_A.comap (projHom (GaloisField p f) (Fin d → GaloisField p f))).map
        (GammaL (GaloisField p f) (Fin d → GaloisField p f)).subtype
      8 ≤ d ∧ (p ^ f) ^ (7 * d) < Nat.card G_A := by
  classical
  let K := GaloisField p f
  let A := Fin d → K
  let B := Fin b_ext → K
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Nontrivial A := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  let _ : Nontrivial B := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  obtain ⟨πA, πB, hcompat⟩ := isTensor_projHoms (K := K) (A := A) (B := B) ht
  refine ⟨πA, πB, hcompat, ?_⟩
  dsimp only
  set H_A := πA.range.map (PGammaL K A).subtype
  set G_A := (H_A.comap (projHom K A)).map (GammaL K A).subtype
  have hle : Nat.card G_ext ≤ Nat.card G_A * Nat.card (PGammaL K B) :=
    isTensor_card_le (K := K) (A := A) (B := B) (by rw [Module.finrank_fin_fun]; omega)
      ht πA πB hcompat
  have hqpos : 0 < p ^ f := pow_pos (Fact.out : p.Prime).pos f
  have hq2 : 2 ≤ p ^ f := by
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    calc 2 ≤ p := (Fact.out : p.Prime).two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ f := Nat.pow_le_pow_right hp_pos hf
  have hGA_8d : (p ^ f) ^ (8 * d) < Nat.card G_A := by
    by_cases hb1 : b_ext = 1
    · subst hb1
      have hB1 : Nat.card (PGammaL K B) = 1 := card_PGammaL_finOne
      rw [hB1, mul_one] at hle
      have h8d : (p ^ f) ^ (8 * d) = (p ^ f) ^ (8 * d * 1) := by ring_nf
      exact h8d ▸ lt_of_lt_of_le hBig hle
    · have hb2 : 2 ≤ b_ext := by omega
      have hPG : Nat.card (PGammaL K B) < (p ^ f) ^ (b_ext * b_ext) :=
        card_PGammaL_lt_pow (p := p) (f := f) (d := b_ext) hf hb2
      have hpow_le : (p ^ f) ^ (8 * d) * Nat.card (PGammaL K B) ≤ (p ^ f) ^ (8 * d * b_ext) := by
        have hexp : 8 * d + b_ext * b_ext ≤ 8 * d * b_ext := by
          have : b_ext * b_ext ≤ d * b_ext := Nat.mul_le_mul_right b_ext hbd
          have : 8 * d ≤ 7 * d * b_ext := by nlinarith
          nlinarith
        calc (p ^ f) ^ (8 * d) * Nat.card (PGammaL K B)
            ≤ (p ^ f) ^ (8 * d) * (p ^ f) ^ (b_ext * b_ext) := Nat.mul_le_mul_left _ hPG.le
          _ = (p ^ f) ^ (8 * d + b_ext * b_ext) := (pow_add _ _ _).symm
          _ ≤ (p ^ f) ^ (8 * d * b_ext) := Nat.pow_le_pow_right (by omega) hexp
      have hmul_lt : (p ^ f) ^ (8 * d) * Nat.card (PGammaL K B) <
          Nat.card G_A * Nat.card (PGammaL K B) :=
        lt_of_le_of_lt hpow_le (lt_of_lt_of_le hBig hle)
      exact Nat.lt_of_mul_lt_mul_right hmul_lt
  have hd8 : 8 ≤ d := by
    by_contra hd7
    have hdle7 : d ≤ 7 := by omega
    have hGL : Nat.card G_A ≤ Nat.card (GammaL K A) := by
      refine Nat.card_le_card_of_injective (fun x => ⟨x.1, by
        obtain ⟨y, -, hy⟩ := Subgroup.mem_map.1 x.2; rw [← hy]; exact y.2⟩) ?_
      intro a b h; exact Subtype.ext (congrArg (fun z : GammaL K A => (z : Perm A)) h)
    have hlt := card_GammaL_lt_pow_eight (p := p) (f := f) (d := d) hf (by omega : 1 ≤ d) hdle7
    exact absurd hGA_8d (not_lt_of_ge (hGL.trans hlt.le))
  have h7d_le_8d : (p ^ f) ^ (7 * d) ≤ (p ^ f) ^ (8 * d) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨hd8, lt_of_le_of_lt h7d_le_8d hGA_8d⟩

lemma deletedPerm_scalar_eq_one {K : Type*} [Field K] {c : ℕ} (hc : 5 ≤ c)
    {u : Kˣ} {τ : Perm (Fin c)}
    (h : ∀ x : DeletedPermModule K c, deletedPermLinear K c τ x = (u : K) • x) :
    τ = 1 ∧ u = 1 := by
  have hτ : τ = 1 := by
    by_contra hne
    have hmov : ∃ i : Fin c, τ i ≠ i := by
      by_contra hall
      push Not at hall
      exact hne (Equiv.ext hall)
    obtain ⟨i, hi⟩ := hmov
    let j := τ i
    have hj : j ≠ i := hi
    have h3 : ∃ k : Fin c, k ≠ i ∧ k ≠ j ∧ τ k ≠ i := by
      let S : Finset (Fin c) := {i, j, τ⁻¹ i}
      have hcard : S.card ≤ 3 := by
        calc S.card ≤ ({j, τ⁻¹ i} : Finset (Fin c)).card + 1 := Finset.card_insert_le i {j, τ⁻¹ i}
          _ ≤ 2 + 1 := Nat.add_le_add Finset.card_le_two le_rfl
          _ = 3 := by norm_num
      have hlt : S.card < Fintype.card (Fin c) := by rw [Fintype.card_fin]; omega
      obtain ⟨k, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [S, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, not_or, true_and] at hk
      refine ⟨k, hk.1, hk.2.1, fun hki => hk.2.2 ?_⟩
      rw [← hki, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
    obtain ⟨k, hki, hkj, hτki⟩ := h3
    have heq := h (mk_e K c i k)
    rw [deletedPermLinear_mk_e] at heq
    have hdiff : (Submodule.Quotient.mk (vec_e K c j (τ k) - (u : K) • vec_e K c i k) :
        DeletedPermModule K c) = 0 := by
      change mk_e K c j (τ k) - (u : K) • mk_e K c i k = 0
      rw [heq, sub_self]
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype] at hdiff
    obtain ⟨r, hr⟩ := hdiff
    have hr0 : r = 0 := by
      let T : Finset (Fin c) := {i, j, k, τ k}
      have hcard : T.card ≤ 4 := by
        calc T.card ≤ ({j, k, τ k} : Finset (Fin c)).card + 1 := Finset.card_insert_le i {j, k, τ k}
          _ ≤ ({k, τ k} : Finset (Fin c)).card + 1 + 1 :=
              Nat.add_le_add_right (Finset.card_insert_le j {k, τ k}) 1
          _ ≤ 2 + 1 + 1 :=
              Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_two (a := k) (b := τ k)) 1) 1
          _ = 4 := by norm_num
      have hlt : T.card < Fintype.card (Fin c) := by rw [Fintype.card_fin]; omega
      obtain ⟨x, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hx_not := hx.2
      simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hx_not
      have hval := congrFun hr x
      change (vec_e K c j (τ k)).1 x - (u : K) * (vec_e K c i k).1 x = r at hval
      simp only [vec_e, if_neg hx_not.1, if_neg hx_not.2.1, if_neg hx_not.2.2.1, if_neg hx_not.2.2.2,
        sub_zero, mul_zero] at hval
      exact hval.symm
    have hvi := congrFun hr i
    change (vec_e K c j (τ k)).1 i - (u : K) * (vec_e K c i k).1 i = r at hvi
    rw [hr0] at hvi
    simp only [vec_e, if_neg hj.symm, if_neg hτki.symm, if_pos rfl, if_neg hki.symm,
      sub_zero, zero_sub, mul_one, neg_eq_zero, mul_neg] at hvi
    exact u.ne_zero (by simpa using hvi)
  refine ⟨hτ, ?_⟩
  subst hτ
  have heq := h (mk_e K c ⟨0, by omega⟩ ⟨1, by omega⟩)
  change mk_e K c ⟨0, by omega⟩ ⟨1, by omega⟩ = (u : K) • mk_e K c ⟨0, by omega⟩ ⟨1, by omega⟩ at heq
  have hsub : ((1 : K) - (u : K)) • mk_e K c ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by
    rw [sub_smul, one_smul, ← heq, sub_self]
  have hne := mk_e_ne_zero (K := K) (by omega : 3 ≤ c)
    (i := (⟨0, by omega⟩ : Fin c)) (j := (⟨1, by omega⟩ : Fin c)) (by simp)
  rcases smul_eq_zero.1 hsub with hz | hz
  · exact Units.ext (sub_eq_zero.1 hz).symm
  · exact absurd hz hne

private lemma deletedPerm_drop_fixed {p : ℕ} [Fact p.Prime] {c : ℕ} (hc : 5 ≤ c) (hpc : p ∣ c)
    (i₀ : Fin c) :
    ∃ (e_drop : DeletedPermModule (GaloisField p 1) c ≃ₗ[GaloisField p 1]
        DeletedPermModule (GaloisField p 1) (c - 1)),
      ∀ σ : Perm (Fin c), σ i₀ = i₀ →
        ∃ σ' : Perm (Fin (c - 1)),
          ∀ x : DeletedPermModule (GaloisField p 1) c,
            e_drop (deletedPermLinear (GaloisField p 1) c σ x) =
              deletedPermLinear (GaloisField p 1) (c - 1) σ' (e_drop x) := by
  classical
  let K := GaloisField p 1
  obtain ⟨n, hn⟩ : ∃ n, c = n + 1 := ⟨c - 1, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  subst hn
  change ∃ (e_drop : DeletedPermModule K (n + 1) ≃ₗ[K] DeletedPermModule K (n + 1 - 1)), _
  have hn_sub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  suffices ∃ (e_drop : DeletedPermModule K (n + 1) ≃ₗ[K] DeletedPermModule K n),
      ∀ σ : Perm (Fin (n + 1)), σ i₀ = i₀ →
        ∃ σ' : Perm (Fin n),
          ∀ x : DeletedPermModule K (n + 1),
            e_drop (deletedPermLinear K (n + 1) σ x) =
              deletedPermLinear K n σ' (e_drop x) by
    simpa [hn_sub] using this
  have hcharK : (n + 1 : K) = 0 := by
    have hp_cast : ((p : ℕ) : K) = 0 := CharP.cast_eq_zero K p
    obtain ⟨t, ht⟩ := hpc
    have hcast : ((n + 1 : ℕ) : K) = ((p * t : ℕ) : K) := congrArg Nat.cast ht
    push_cast at hcast
    rw [hp_cast, zero_mul] at hcast
    exact hcast
  have hn_neg1 : (n : K) = -1 := by
    have : (n : K) + 1 = 0 := by simpa using hcharK
    exact eq_neg_of_add_eq_zero_left this
  let f_inj : Fin n → {k : Fin (n + 1) // k ≠ i₀} := fun j => ⟨i₀.succAbove j, i₀.succAbove_ne j⟩
  have hf_bij : Function.Bijective f_inj :=
    (Fintype.bijective_iff_injective_and_card f_inj).2
      ⟨fun j₁ j₂ h => Fin.succAbove_right_injective (congrArg Subtype.val h), by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin]
        simp⟩
  let e_rest : Fin n ≃ {k : Fin (n + 1) // k ≠ i₀} := Equiv.ofBijective f_inj hf_bij
  have he_rest_apply : ∀ j : Fin n, (e_rest j).1 = i₀.succAbove j := fun _ => rfl
  have he_rest_symm_succ : ∀ j : Fin n,
      e_rest.symm ⟨i₀.succAbove j, i₀.succAbove_ne j⟩ = j := fun j =>
    e_rest.symm_apply_apply j
  have he_succ_symm : ∀ (k : Fin (n + 1)) (hk : k ≠ i₀),
      i₀.succAbove (e_rest.symm ⟨k, hk⟩) = k := fun k hk =>
    congrArg Subtype.val (e_rest.apply_symm_apply ⟨k, hk⟩)
  let toSumZero : sumZeroSubmodule K (n + 1) →ₗ[K] sumZeroSubmodule K n :=
    { toFun := fun v => ⟨fun j => v.1 (i₀.succAbove j) - v.1 i₀, by
        change ∑ j : Fin n, (v.1 (i₀.succAbove j) - v.1 i₀) = 0
        have hv : ∑ i : Fin (n + 1), v.1 i = 0 := v.2
        rw [Fin.sum_univ_succAbove _ i₀] at hv
        have hsum_j : ∑ j : Fin n, v.1 (i₀.succAbove j) = - v.1 i₀ :=
          eq_neg_of_add_eq_zero_right (by simpa [add_comm] using hv)
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          hsum_j, hn_neg1]
        ring⟩
      map_add' := fun u v => Subtype.ext (funext fun j => by
        change (u.1 (i₀.succAbove j) + v.1 (i₀.succAbove j)) - (u.1 i₀ + v.1 i₀) =
          (u.1 (i₀.succAbove j) - u.1 i₀) + (v.1 (i₀.succAbove j) - v.1 i₀)
        ring)
      map_smul' := fun a v => Subtype.ext (funext fun j => by
        change a * v.1 (i₀.succAbove j) - a * v.1 i₀ =
          a * (v.1 (i₀.succAbove j) - v.1 i₀)
        ring) }
  let liftFn : sumZeroSubmodule K n →ₗ[K] sumZeroSubmodule K (n + 1) :=
    { toFun := fun w => ⟨fun i => if hi : i = i₀ then 0 else w.1 (e_rest.symm ⟨i, hi⟩), by
        change ∑ i : Fin (n + 1), (if hi : i = i₀ then (0 : K) else w.1 (e_rest.symm ⟨i, hi⟩)) = 0
        rw [Fin.sum_univ_succAbove _ i₀]
        have hzero : (if hi : i₀ = i₀ then (0 : K) else w.1 (e_rest.symm ⟨i₀, hi⟩)) = 0 := dif_pos rfl
        rw [hzero, zero_add]
        have hsum : (∑ j : Fin n,
            (if h : i₀.succAbove j = i₀ then (0 : K) else w.1 (e_rest.symm ⟨i₀.succAbove j, h⟩))) =
            ∑ j : Fin n, w.1 j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [dif_neg (i₀.succAbove_ne j), he_rest_symm_succ]
        rw [hsum]
        exact w.2⟩
      map_add' := fun u v => Subtype.ext (funext fun i => by
        change (if hi : i = i₀ then (0 : K) else u.1 _ + v.1 _) =
          (if hi : i = i₀ then (0 : K) else u.1 _) + (if hi : i = i₀ then (0 : K) else v.1 _)
        split_ifs <;> ring)
      map_smul' := fun a w => Subtype.ext (funext fun i => by
        change (if hi : i = i₀ then (0 : K) else a * w.1 _) =
          a * (if hi : i = i₀ then (0 : K) else w.1 _)
        split_ifs <;> ring) }
  let fwd : DeletedPermModule K (n + 1) →ₗ[K] DeletedPermModule K n :=
    Submodule.mapQ _ _ toSumZero (by
      rintro ⟨v, hv⟩ ⟨r, hr⟩
      have hr' : ∀ x, v x = r := congrFun hr
      refine ⟨0, funext fun j => ?_⟩
      change v (i₀.succAbove j) - v i₀ = 0
      rw [hr', hr', sub_self])
  let bwd : DeletedPermModule K n →ₗ[K] DeletedPermModule K (n + 1) :=
    Submodule.mapQ _ _ liftFn (by
      rintro ⟨w, hw⟩ ⟨r, hr⟩
      have hr' : ∀ x, w x = r := congrFun hr
      have hr0 : r = 0 := by
        have hs : ∑ j : Fin n, w j = 0 := hw
        simp_rw [hr', Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hn_neg1] at hs
        have : -r = 0 := by simpa using hs
        exact neg_eq_zero.1 this
      subst hr0
      refine ⟨0, funext fun i => ?_⟩
      change (if hi : i = i₀ then (0 : K) else w (e_rest.symm ⟨i, hi⟩)) = 0
      split_ifs with hi
      · rfl
      · exact hr' (e_rest.symm ⟨i, hi⟩))
  let e_drop : DeletedPermModule K (n + 1) ≃ₗ[K] DeletedPermModule K n :=
    { toLinearMap := fwd
      invFun := bwd
      left_inv := fun q => by
        induction q using Submodule.Quotient.induction_on with
        | H v =>
          change bwd (fwd (Submodule.Quotient.mk v)) = Submodule.Quotient.mk v
          change Submodule.Quotient.mk (liftFn (toSumZero v)) = Submodule.Quotient.mk v
          rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype]
          refine ⟨-v.1 i₀, funext fun i => ?_⟩
          change (if hi : i = i₀ then 0 else v.1 (i₀.succAbove (e_rest.symm ⟨i, hi⟩)) - v.1 i₀) -
            v.1 i = -v.1 i₀
          by_cases hi : i = i₀
          · subst hi; simp
          · rw [dif_neg hi, he_succ_symm i hi]; ring
      right_inv := fun q => by
        induction q using Submodule.Quotient.induction_on with
        | H w =>
          change fwd (bwd (Submodule.Quotient.mk w)) = Submodule.Quotient.mk w
          change Submodule.Quotient.mk (toSumZero (liftFn w)) = Submodule.Quotient.mk w
          congr 1
          refine Subtype.ext (funext fun j => ?_)
          change (if h : i₀.succAbove j = i₀ then (0 : K) else
              w.1 (e_rest.symm ⟨i₀.succAbove j, h⟩)) -
            (if hi : i₀ = i₀ then (0 : K) else w.1 (e_rest.symm ⟨i₀, hi⟩)) = w.1 j
          rw [dif_neg (i₀.succAbove_ne j), dif_pos rfl, he_rest_symm_succ, sub_zero] }
  refine ⟨e_drop, fun σ hσ => ?_⟩
  have hσ_ne : ∀ j : Fin n, σ (i₀.succAbove j) ≠ i₀ := fun j heq =>
    i₀.succAbove_ne j (σ.injective (heq.trans hσ.symm))
  have hσi : σ⁻¹ i₀ = i₀ := σ.injective (by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hσ])
  have hσi_ne : ∀ j : Fin n, σ⁻¹ (i₀.succAbove j) ≠ i₀ := fun j heq =>
    i₀.succAbove_ne j (σ⁻¹.injective (heq.trans hσi.symm))
  let σ' : Perm (Fin n) :=
    { toFun := fun j => e_rest.symm ⟨σ (i₀.succAbove j), hσ_ne j⟩
      invFun := fun j => e_rest.symm ⟨σ⁻¹ (i₀.succAbove j), hσi_ne j⟩
      left_inv := fun j => by
        dsimp only
        apply Fin.succAbove_right_injective (p := i₀)
        rw [he_succ_symm _ (hσi_ne _), he_succ_symm _ (hσ_ne j), ← Perm.mul_apply, inv_mul_cancel,
          Perm.one_apply]
      right_inv := fun j => by
        dsimp only
        apply Fin.succAbove_right_injective (p := i₀)
        rw [he_succ_symm _ (hσ_ne _), he_succ_symm _ (hσi_ne j), ← Perm.mul_apply, mul_inv_cancel,
          Perm.one_apply] }
  refine ⟨σ', fun x => ?_⟩
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    change Submodule.Quotient.mk (toSumZero (sumZeroPermLinear K (n + 1) σ v)) =
      Submodule.Quotient.mk (sumZeroPermLinear K n σ' (toSumZero v))
    congr 1
    refine Subtype.ext (funext fun j => ?_)
    change v.1 (σ⁻¹ (i₀.succAbove j)) - v.1 (σ⁻¹ i₀) =
      v.1 (i₀.succAbove (σ'⁻¹ j)) - v.1 i₀
    have hσ'i : i₀.succAbove (σ'⁻¹ j) = σ⁻¹ (i₀.succAbove j) := by
      change i₀.succAbove (e_rest.symm ⟨σ⁻¹ (i₀.succAbove j), hσi_ne j⟩) = _
      rw [he_succ_symm]
    rw [hσ'i, hσi]

private def subFromFinset (K : Type*) [Field K] {c : ℕ} (S : Finset (Fin c)) :
    Submodule K (DeletedPermModule K c) where
  carrier := {q | ∃ v : sumZeroSubmodule K c, (∀ i ∉ S, v.1 i = 0) ∧
    Submodule.Quotient.mk v = q}
  zero_mem' := ⟨0, fun _ _ => rfl, rfl⟩
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u + v, fun i hi => by simp [hu i hi, hv i hi], rfl⟩
  smul_mem' := by
    rintro a _ ⟨v, hv, rfl⟩
    exact ⟨a • v, fun i hi => by simp [hv i hi], rfl⟩

private lemma subFromFinset_map_perm {K : Type*} [Field K] {c : ℕ} (S : Finset (Fin c))
    (σ : Perm (Fin c)) :
    (deletedPermLinear K c σ) '' (subFromFinset K S : Set (DeletedPermModule K c)) =
      (subFromFinset K (S.image σ) : Set (DeletedPermModule K c)) := by
  ext q
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨sumZeroPermLinear K c σ v, fun i hi => ?_, rfl⟩
    apply hv
    intro hmem
    exact hi (Finset.mem_image.2 ⟨σ⁻¹ i, hmem, by simp⟩)
  · rintro ⟨w, hw, rfl⟩
    refine ⟨Submodule.Quotient.mk (sumZeroPermLinear K c σ⁻¹ w), ⟨sumZeroPermLinear K c σ⁻¹ w,
      fun i hi => ?_, rfl⟩, ?_⟩
    · apply hw
      intro hmem
      obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.1 hmem
      have hj' : j = i := σ.injective (hj_eq.trans (by simp : (σ⁻¹ : Perm (Fin c))⁻¹ i = σ i))
      exact hi (hj' ▸ hj)
    · change Submodule.Quotient.mk (sumZeroPermLinear K c σ (sumZeroPermLinear K c σ⁻¹ w)) = _
      congr 1
      exact Subtype.ext (funext fun i => by simp [sumZeroPermLinear])

private lemma subFromFinset_ne_bot {K : Type*} [Field K] {c : ℕ} (hc3 : 3 ≤ c)
    {S : Finset (Fin c)} (hS : 2 ≤ S.card) : subFromFinset K S ≠ ⊥ := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hS
  rw [Submodule.ne_bot_iff]
  refine ⟨mk_e K c a b, ⟨vec_e K c a b, fun i hi => ?_, rfl⟩, mk_e_ne_zero hc3 hab⟩
  have hia : i ≠ a := fun h => hi (h ▸ ha)
  have hib : i ≠ b := fun h => hi (h ▸ hb)
  change (vec_e K c a b).1 i = 0
  simp [vec_e, hia, hib]

private lemma subFromFinset_mk_e_not_mem_of_two {K : Type*} [Field K] {c : ℕ}
    {S : Finset (Fin c)} {a x y : Fin c} (ha : a ∈ S) (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y) :
    mk_e K c a x ∉ subFromFinset K S := by
  rintro ⟨v, hv, hveq⟩
  have hdiff : (Submodule.Quotient.mk (vec_e K c a x) : DeletedPermModule K c) -
      Submodule.Quotient.mk v = 0 := by
    change mk_e K c a x - Submodule.Quotient.mk v = 0
    rw [hveq, sub_self]
  rw [← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    Submodule.coe_subtype] at hdiff
  obtain ⟨r, hr⟩ := hdiff
  have hax : a ≠ x := fun h => hx (h ▸ ha)
  have hay : a ≠ y := fun h => hy (h ▸ ha)
  have hval_x := congrFun hr x
  change (vec_e K c a x).1 x - v.1 x = r at hval_x
  simp only [vec_e, if_neg hax.symm, if_pos rfl, hv x hx, sub_zero, zero_sub] at hval_x
  have hval_y := congrFun hr y
  change (vec_e K c a x).1 y - v.1 y = r at hval_y
  simp only [vec_e, if_neg hay.symm, if_neg hxy.symm, hv y hy, sub_zero] at hval_y
  have hneg : (-1 : K) = 0 := hval_x.trans hval_y.symm
  exact one_ne_zero (neg_eq_zero.1 hneg)

private lemma subFromFinset_mk_e_not_mem_of_not_dvd {p : ℕ} [Fact p.Prime] {c : ℕ}
    (hndvd : ¬ p ∣ c) {S : Finset (Fin c)} {a x : Fin c} (ha : a ∈ S) (hx : x ∉ S) :
    mk_e (GaloisField p 1) c a x ∉ subFromFinset (GaloisField p 1) S := by
  rintro ⟨v, hv, hveq⟩
  have hdiff : (Submodule.Quotient.mk (vec_e (GaloisField p 1) c a x) :
      DeletedPermModule (GaloisField p 1) c) - Submodule.Quotient.mk v = 0 := by
    change mk_e (GaloisField p 1) c a x - Submodule.Quotient.mk v = 0
    rw [hveq, sub_self]
  rw [← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    Submodule.coe_subtype] at hdiff
  obtain ⟨r, hr⟩ := hdiff
  have hsum : ∑ i : Fin c, ((vec_e (GaloisField p 1) c a x).1 i - v.1 i) =
      ∑ _i : Fin c, r :=
    Finset.sum_congr rfl fun i _ => congrFun hr i
  rw [Finset.sum_sub_distrib, (vec_e (GaloisField p 1) c a x).2, v.2, sub_zero,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
  have hc0 : (c : GaloisField p 1) ≠ 0 := by
    intro hc_eq
    exact hndvd ((CharP.cast_eq_zero_iff (GaloisField p 1) p c).1 hc_eq)
  have hr0 : r = 0 := (mul_eq_zero.1 hsum.symm).resolve_left hc0
  have hax : a ≠ x := fun h => hx (h ▸ ha)
  have hval := congrFun hr x
  change (vec_e (GaloisField p 1) c a x).1 x - v.1 x = r at hval
  simp only [vec_e, if_neg hax.symm, if_pos rfl, hv x hx, hr0, sub_zero, zero_sub] at hval
  exact one_ne_zero (neg_eq_zero.1 hval)

private lemma c1_deletedPerm_contradicts {p m d c : ℕ} [Fact p.Prime]
    {G₀ : Subgroup (Perm (Fin m → ZMod p))}
    (hIrr : ∀ W : Submodule (ZMod p) (Fin m → ZMod p),
      (∀ g ∈ G₀, g '' (W : Set _) = (W : Set _)) → W = ⊥ ∨ W = ⊤)
    {b_ext : ℕ}
    [Nontrivial (Fin d → GaloisField p 1)] [Nontrivial (Fin b_ext → GaloisField p 1)]
    (ι : (Fin m → ZMod p) ≃+
      TensorProduct (GaloisField p 1) (Fin d → GaloisField p 1) (Fin b_ext → GaloisField p 1))
    (ht : IsTensorSemilinear (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (πA : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p 1) (Fin d → GaloisField p 1))
    (hcompat : ∀ (g : G₀.map (permCongrHom ι.toEquiv).toMonoidHom)
      (σ : GaloisField p 1 ≃+* GaloisField p 1)
      (gA : Perm (Fin d → GaloisField p 1)) (gB : Perm (Fin b_ext → GaloisField p 1))
      (hgA : gA ∈ GammaL (GaloisField p 1) (Fin d → GaloisField p 1))
      (hgB : gB ∈ GammaL (GaloisField p 1) (Fin b_ext → GaloisField p 1)),
      (∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField p 1] w) = (gA u) ⊗ₜ[GaloisField p 1] (gB w)) →
      (πA g : Perm (ℙ (GaloisField p 1) (Fin d → GaloisField p 1))) = projPerm ⟨gA, hgA⟩ ∧
      True)
    {G_A : Subgroup (Perm (Fin d → GaloisField p 1))}
    (hGA_eq : G_A = ((πA.range.map (PGammaL _ _).subtype).comap
      (projHom (GaloisField p 1) (Fin d → GaloisField p 1))).map (GammaL _ _).subtype)
    (eV : (Fin d → GaloisField p 1) ≃ₗ[GaloisField p 1] DeletedPermModule (GaloisField p 1) c)
    (π_S : G_A →* Perm (Fin c))
    (hπS_act : ∀ (g : G_A), ∃ u : (GaloisField p 1)ˣ,
      ∀ x : DeletedPermModule (GaloisField p 1) c,
        eV ((g : Perm _) (eV.symm x)) =
          (u : GaloisField p 1) • deletedPermLinear (GaloisField p 1) c (π_S g) x)
    (W_q : Submodule (GaloisField p 1) (DeletedPermModule (GaloisField p 1) c))
    (hW_ne_bot : W_q ≠ ⊥) (hW_ne_top : W_q ≠ ⊤)
    (hW_inv : ∀ g : G_A,
      (deletedPermLinear (GaloisField p 1) c (π_S g)) '' (W_q : Set _) = (W_q : Set _)) :
    False := by
  let K := GaloisField p 1
  let A := Fin d → K
  let W : Submodule K A := W_q.map eV.symm.toLinearMap
  have hW_bot : W ≠ ⊥ := by
    intro hb
    apply hW_ne_bot
    rw [Submodule.eq_bot_iff]
    intro x hx
    have : eV.symm x ∈ W := ⟨x, hx, rfl⟩
    rw [hb, Submodule.mem_bot] at this
    exact eV.symm.injective (this.trans eV.symm.map_zero.symm)
  have hW_top : W ≠ ⊤ := by
    intro ht_eq
    apply hW_ne_top
    rw [Submodule.eq_top_iff']
    intro x
    have hx : eV.symm x ∈ W := ht_eq ▸ Submodule.mem_top
    obtain ⟨y, hy, hyx⟩ := hx
    have hxy := eV.symm.injective hyx
    rwa [← hxy]
  have hW_GA : ∀ g ∈ G_A, g '' (W : Set A) = (W : Set A) := by
    intro g hg
    obtain ⟨u, hu⟩ := hπS_act ⟨g, hg⟩
    have hinv_u : ∀ x ∈ W_q,
        (deletedPermLinear K c (π_S ⟨g, hg⟩)⁻¹) x ∈ W_q := fun x hx => by
      have h' : x ∈ (deletedPermLinear K c (π_S ⟨g, hg⟩)) '' (W_q : Set _) :=
        (Set.ext_iff.1 (hW_inv ⟨g, hg⟩) x).2 hx
      obtain ⟨y, hy, hyx⟩ := h'
      have heq : (deletedPermLinear K c (π_S ⟨g, hg⟩)⁻¹) x = y := by
        have hcomp : (deletedPermLinear K c (π_S ⟨g, hg⟩)⁻¹ * deletedPermLinear K c (π_S ⟨g, hg⟩)) y = y := by
          rw [← map_mul, inv_mul_cancel, map_one]; rfl
        rw [← hyx]; exact hcomp
      rwa [heq]
    ext a
    constructor
    · rintro ⟨a₀, ⟨q₀, hq₀, rfl⟩, rfl⟩
      have hq' : deletedPermLinear K c (π_S ⟨g, hg⟩) q₀ ∈ W_q :=
        (Set.ext_iff.1 (hW_inv ⟨g, hg⟩) _).1 ⟨q₀, hq₀, rfl⟩
      refine ⟨(u : K) • deletedPermLinear K c (π_S ⟨g, hg⟩) q₀, W_q.smul_mem _ hq', ?_⟩
      apply eV.injective
      change eV (eV.symm _) = eV (g (eV.symm q₀))
      rw [eV.apply_symm_apply]
      exact (hu q₀).symm
    · intro ha
      obtain ⟨q, hq, rfl⟩ := ha
      have hq' : (u⁻¹ : Kˣ) • deletedPermLinear K c (π_S ⟨g, hg⟩)⁻¹ q ∈ W_q :=
        W_q.smul_mem _ (hinv_u q hq)
      refine ⟨eV.symm ((u⁻¹ : Kˣ) • deletedPermLinear K c (π_S ⟨g, hg⟩)⁻¹ q),
        ⟨_, hq', rfl⟩, ?_⟩
      apply eV.injective
      change eV (g (eV.symm _)) = eV (eV.symm q)
      rw [eV.apply_symm_apply]
      have hmul := hu ((u⁻¹ : Kˣ) • deletedPermLinear K c (π_S ⟨g, hg⟩)⁻¹ q)
      change eV (g (eV.symm _)) = _ at hmul
      rw [hmul]
      rw [show ((u⁻¹ : Kˣ) • deletedPermLinear K c (π_S ⟨g, hg⟩)⁻¹ q) =
        ((u⁻¹ : Kˣ) : K) • deletedPermLinear K c (π_S ⟨g, hg⟩)⁻¹ q from rfl]
      rw [map_smul, ← LinearEquiv.coe_toEquiv]
      have hinv_id : ((deletedPermLinear K c (π_S ⟨g, hg⟩)).toEquiv)
          (deletedPermLinear K c (π_S ⟨g, hg⟩)⁻¹ q) = q := by
        change (deletedPermLinear K c (π_S ⟨g, hg⟩) * deletedPermLinear K c (π_S ⟨g, hg⟩)⁻¹) q = q
        rw [← map_mul, mul_inv_cancel, map_one]; rfl
      rw [hinv_id, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
  have hC1 : IsAschbacherC1 (K := K) G_A := ⟨W, hW_bot, hW_top, hW_GA⟩
  have hdim_gt1 : 1 < Module.finrank K A := by
    by_contra hle
    have hfin1 : Module.finrank K A ≤ 1 := Nat.le_of_not_lt hle
    have hW_fin : Module.finrank K W = 0 ∨ Module.finrank K W = Module.finrank K A := by
      have hleW := Submodule.finrank_le W
      omega
    rcases hW_fin with hz | htop_dim
    · exact hW_bot (Submodule.finrank_eq_zero.1 hz)
    · exact hW_top (Submodule.eq_top_of_finrank_eq htop_dim)
  exact c1_of_G_A_contradicts hIrr ι ht πA (fun g σ gA gB hgA hgB h => (hcompat g σ gA gB hgA hgB h).1)
    hdim_gt1 (hGA_eq ▸ hC1)

private lemma c2_deletedPerm_two_blocks {p m d : ℕ} [Fact p.Prime] (hp2 : p = 2)
    {G₀ : Subgroup (Perm (Fin m → ZMod p))}
    (hIrr : ∀ W : Submodule (ZMod p) (Fin m → ZMod p),
      (∀ g ∈ G₀, g '' (W : Set _) = (W : Set _)) → W = ⊥ ∨ W = ⊤)
    {b_ext : ℕ}
    [Nontrivial (Fin d → GaloisField p 1)] [Nontrivial (Fin b_ext → GaloisField p 1)]
    (ι : (Fin m → ZMod p) ≃+
      TensorProduct (GaloisField p 1) (Fin d → GaloisField p 1) (Fin b_ext → GaloisField p 1))
    (ht : IsTensorSemilinear (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (πA : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p 1) (Fin d → GaloisField p 1))
    (hcompat : ∀ (g : G₀.map (permCongrHom ι.toEquiv).toMonoidHom)
      (σ : GaloisField p 1 ≃+* GaloisField p 1)
      (gA : Perm (Fin d → GaloisField p 1)) (gB : Perm (Fin b_ext → GaloisField p 1))
      (hgA : gA ∈ GammaL (GaloisField p 1) (Fin d → GaloisField p 1))
      (hgB : gB ∈ GammaL (GaloisField p 1) (Fin b_ext → GaloisField p 1)),
      (∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField p 1] w) = (gA u) ⊗ₜ[GaloisField p 1] (gB w)) →
      (πA g : Perm (ℙ (GaloisField p 1) (Fin d → GaloisField p 1))) = projPerm ⟨gA, hgA⟩ ∧ True)
    {G_A : Subgroup (Perm (Fin d → GaloisField p 1))}
    (hGA_eq : G_A = ((πA.range.map (PGammaL _ _).subtype).comap
      (projHom (GaloisField p 1) (Fin d → GaloisField p 1))).map (GammaL _ _).subtype)
    {c : ℕ} (hc3 : 3 ≤ c)
    (eV : (Fin d → GaloisField p 1) ≃ₗ[GaloisField p 1] DeletedPermModule (GaloisField p 1) c)
    (π_S : G_A →* Perm (Fin c))
    (htrans : MulAction.IsPretransitive π_S.range (Fin c))
    (hπS_act : ∀ (g : G_A), ∃ u : (GaloisField p 1)ˣ,
      ∀ x : DeletedPermModule (GaloisField p 1) c,
        eV ((g : Perm _) (eV.symm x)) =
          (u : GaloisField p 1) • deletedPermLinear (GaloisField p 1) c (π_S g) x)
    (B2 : Fin 2 → Finset (Fin c)) {s : ℕ} (hs2 : 2 ≤ s) (hs_odd : Odd s)
    (hB2_disj : ∀ i j : Fin 2, i ≠ j → Disjoint (B2 i) (B2 j))
    (hB2_card : ∀ j : Fin 2, (B2 j).card = s)
    (hB2_cover : ∀ x : Fin c, ∃ j : Fin 2, x ∈ B2 j)
    (hB2_perm : ∀ g : G_A, ∃ τ : Perm (Fin 2), ∀ j,
      (B2 j).image (π_S g) = B2 (τ j))
    (hB2_trans : ∀ i j : Fin 2, ∃ g : G_A, (B2 i).image (π_S g) = B2 j) :
    IsLinearlyImprimitive (K := ZMod p) G₀ := by
  classical
  let K := GaloisField p 1
  let A := Fin d → K
  let W2 : Fin 2 → Submodule K (DeletedPermModule K c) := fun j => subFromFinset K (B2 j)
  let W_sub : Fin 2 → Submodule K A := fun j => (W2 j).map eV.symm.toLinearMap
  have htwo_cast : ((p : ℕ) : K) = 0 := CharP.cast_eq_zero K p
  have htwo : (2 : K) = 0 := by simpa [hp2] using htwo_cast
  have hs_one : (s : K) = 1 := by
    obtain ⟨m₀, hm₀⟩ := hs_odd
    rw [hm₀]
    push_cast
    simp [htwo]
  have hadd_self : ∀ x : K, x + x = 0 := fun x => by
    calc x + x = (2 : K) * x := (two_mul x).symm
      _ = 0 := by rw [htwo, zero_mul]
  have hneg_self : ∀ x : K, -x = x := fun x => (eq_neg_of_add_eq_zero_left (hadd_self x)).symm
  have hunion01 : B2 0 ∪ B2 1 = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    obtain ⟨j, hj⟩ := hB2_cover i
    fin_cases j <;> [exact Or.inl hj; exact Or.inr hj]
  have hW_ne : ∀ j : Fin 2, W_sub j ≠ ⊥ := fun j => by
    intro hb
    have hne := subFromFinset_ne_bot (K := K) hc3 (by rw [hB2_card j]; exact hs2)
    rw [Submodule.ne_bot_iff] at hne
    obtain ⟨q, hq, hq0⟩ := hne
    have : eV.symm q ∈ W_sub j := ⟨q, hq, rfl⟩
    rw [hb, Submodule.mem_bot] at this
    exact hq0 (eV.symm.injective (this.trans eV.symm.map_zero.symm))
  have hW_sup : iSup W_sub = ⊤ := by
    have hWb_sup : ⨆ j : Fin 2, W2 j = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro q
      induction q using Submodule.Quotient.induction_on with
      | H v =>
        let α : K := ∑ i ∈ B2 0, v.1 i
        have hv0_mem : ∑ i : Fin c, (if i ∈ B2 0 then v.1 i + α else 0) = 0 := by
          rw [← Finset.sum_filter]
          have hflt : Finset.univ.filter (· ∈ B2 0) = B2 0 := by ext i; simp
          rw [hflt, Finset.sum_add_distrib, Finset.sum_const, hB2_card 0, nsmul_eq_mul, hs_one,
            one_mul]
          exact hadd_self α
        have hv1_mem : ∑ i : Fin c, (if i ∈ B2 1 then v.1 i + α else 0) = 0 := by
          rw [← Finset.sum_filter]
          have hflt : Finset.univ.filter (· ∈ B2 1) = B2 1 := by ext i; simp
          have hpart : ∑ i ∈ B2 0, v.1 i + ∑ i ∈ B2 1, v.1 i = 0 := by
            rw [← Finset.sum_union (hB2_disj 0 1 (by decide)), hunion01]
            exact v.2
          have hsum1 : ∑ i ∈ B2 1, v.1 i = α := by
            have := eq_neg_of_add_eq_zero_right hpart
            rwa [hneg_self] at this
          rw [hflt, Finset.sum_add_distrib, hsum1, Finset.sum_const, hB2_card 1, nsmul_eq_mul,
            hs_one, one_mul]
          exact hadd_self α
        let v₀ : sumZeroSubmodule K c := ⟨fun i => if i ∈ B2 0 then v.1 i + α else 0, hv0_mem⟩
        let v₁ : sumZeroSubmodule K c := ⟨fun i => if i ∈ B2 1 then v.1 i + α else 0, hv1_mem⟩
        have hv0_wb : (Submodule.Quotient.mk v₀ : DeletedPermModule K c) ∈ W2 0 :=
          ⟨v₀, fun i hi => if_neg hi, rfl⟩
        have hv1_wb : (Submodule.Quotient.mk v₁ : DeletedPermModule K c) ∈ W2 1 :=
          ⟨v₁, fun i hi => if_neg hi, rfl⟩
        have hq_eq : (Submodule.Quotient.mk v : DeletedPermModule K c) =
            Submodule.Quotient.mk v₀ + Submodule.Quotient.mk v₁ := by
          symm
          rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq, Submodule.mem_comap,
            Submodule.coe_subtype]
          refine ⟨α, funext fun i => ?_⟩
          change (v₀.1 i + v₁.1 i) - v.1 i = α
          by_cases hi0 : i ∈ B2 0
          · have hi1 : i ∉ B2 1 := Finset.disjoint_left.1 (hB2_disj 0 1 (by decide)) hi0
            simp only [v₀, v₁, if_pos hi0, if_neg hi1, add_zero]; ring
          · have hi1 : i ∈ B2 1 := by
              have := hunion01 ▸ Finset.mem_univ i
              exact (Finset.mem_union.1 this).resolve_left hi0
            simp only [v₀, v₁, if_neg hi0, if_pos hi1, zero_add]; ring
        rw [hq_eq]
        exact Submodule.add_mem _ (Submodule.mem_iSup_of_mem 0 hv0_wb)
          (Submodule.mem_iSup_of_mem 1 hv1_wb)
    rw [Submodule.eq_top_iff']
    intro a
    have ha : eV a ∈ ⨆ j : Fin 2, W2 j := hWb_sup ▸ Submodule.mem_top
    rw [Submodule.mem_iSup_iff_exists_finsupp] at ha
    obtain ⟨f, hf, hfeq⟩ := ha
    have ha_eq : a = f.sum fun j q => eV.symm q := by
      apply eV.injective
      rw [map_finsuppSum]
      convert hfeq.symm using 2
      simp
    rw [ha_eq]
    exact Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j ⟨f j, hf j, rfl⟩
  have hW_disj : ∀ j : Fin 2, Disjoint (W_sub j) (⨆ i ≠ j, W_sub i) := by
    intro j
    rw [Submodule.disjoint_def]
    intro a ha hj'
    have hsup_other : (⨆ i ≠ j, W_sub i) = W_sub (1 - j) := by
      have hj_ne_sym : 1 - j ≠ j := by fin_cases j <;> decide
      refine le_antisymm (iSup₂_le fun i hi => ?_)
        (le_iSup_of_le (1 - j) (le_iSup_of_le hj_ne_sym le_rfl))
      have hij : i = 1 - j := by fin_cases j <;> fin_cases i <;> first | contradiction | decide
      rw [hij]
    rw [hsup_other] at hj'
    obtain ⟨q₀, ⟨v₀, hv₀, rfl⟩, hqa⟩ := ha
    obtain ⟨q₁, ⟨v₁, hv₁, rfl⟩, hqa'⟩ := hj'
    have heq_q : (Submodule.Quotient.mk v₀ : DeletedPermModule K c) =
        Submodule.Quotient.mk v₁ := eV.symm.injective (hqa.trans hqa'.symm)
    rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype] at heq_q
    obtain ⟨r, hr⟩ := heq_q
    have hj_ne : j ≠ 1 - j := by fin_cases j <;> decide
    have hr0 : r = 0 := by
      have hsum : ∑ i ∈ B2 j, (v₀.1 i - v₁.1 i) = ∑ _i ∈ B2 j, r :=
        Finset.sum_congr rfl fun i _ => congrFun hr i
      rw [Finset.sum_const, hB2_card j, nsmul_eq_mul, hs_one, one_mul, Finset.sum_sub_distrib] at hsum
      have hv1_z : ∑ i ∈ B2 j, v₁.1 i = 0 := Finset.sum_eq_zero fun i hi =>
        hv₁ i (Finset.disjoint_left.1 (hB2_disj j (1 - j) hj_ne) hi)
      have hv0_z : ∑ i ∈ B2 j, v₀.1 i = 0 := by
        rw [Finset.sum_subset (Finset.subset_univ (B2 j)) fun i _ hi => hv₀ i hi]
        exact v₀.2
      rw [hv0_z, hv1_z, sub_zero] at hsum
      exact hsum.symm
    have hv0_z : v₀ = 0 := Subtype.ext (funext fun i => by
      by_cases hi : i ∈ B2 j
      · have hsub := congrFun hr i
        change v₀.1 i - v₁.1 i = r at hsub
        rw [hr0, hv₁ i (Finset.disjoint_left.1 (hB2_disj j (1 - j) hj_ne) hi), sub_zero] at hsub
        exact hsub
      · exact hv₀ i hi)
    rw [← hqa, hv0_z, Submodule.Quotient.mk_zero]; simp
  have hW_sub_perm : ∀ g ∈ G_A, ∃ τ : Perm (Fin 2), ∀ j,
      g '' (W_sub j : Set A) = (W_sub (τ j) : Set A) := by
    intro g hg
    obtain ⟨u, hu⟩ := hπS_act ⟨g, hg⟩
    obtain ⟨τ, hτ⟩ := hB2_perm ⟨g, hg⟩
    have hW_img : ∀ j : Fin 2, (deletedPermLinear K c (π_S ⟨g, hg⟩)) '' (W2 j : Set _) =
        (W2 (τ j) : Set _) := fun j => by
      change (deletedPermLinear K c (π_S ⟨g, hg⟩)) '' (subFromFinset K (B2 j) : Set _) =
        (subFromFinset K (B2 (τ j)) : Set _)
      rw [subFromFinset_map_perm, hτ j]
    refine ⟨τ, fun j => ?_⟩
    ext a
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      have hq' : deletedPermLinear K c (π_S ⟨g, hg⟩) q ∈ W2 (τ j) :=
        (Set.ext_iff.1 (hW_img j) _).1 ⟨q, hq, rfl⟩
      refine ⟨(u : K) • deletedPermLinear K c (π_S ⟨g, hg⟩) q, (W2 (τ j)).smul_mem _ hq', ?_⟩
      apply eV.injective
      change eV (eV.symm _) = eV (g (eV.symm q))
      rw [eV.apply_symm_apply]
      exact (hu q).symm
    · intro ha
      obtain ⟨q, hq, rfl⟩ := ha
      have hinv_q : (u⁻¹ : Kˣ) • deletedPermLinear K c (π_S ⟨g, hg⟩)⁻¹ q ∈ W2 j := by
        apply (W2 j).smul_mem
        have h' : q ∈ (deletedPermLinear K c (π_S ⟨g, hg⟩)) '' (W2 j : Set _) :=
          (Set.ext_iff.1 (hW_img j) q).2 hq
        obtain ⟨y, hy, hyq⟩ := h'
        have heq_y : deletedPermLinear K c (π_S ⟨g, hg⟩)⁻¹ q = y := by
          have h1 : (deletedPermLinear K c (π_S ⟨g, hg⟩)⁻¹ * deletedPermLinear K c (π_S ⟨g, hg⟩)) y = y := by
            rw [← map_mul, inv_mul_cancel, map_one]; rfl
          rw [← hyq]; exact h1
        rwa [heq_y]
      refine ⟨eV.symm ((u⁻¹ : Kˣ) • deletedPermLinear K c (π_S ⟨g, hg⟩)⁻¹ q),
        ⟨_, hinv_q, rfl⟩, ?_⟩
      apply eV.injective
      change eV (g (eV.symm _)) = eV (eV.symm q)
      rw [eV.apply_symm_apply]
      have hmul := hu ((u⁻¹ : Kˣ) • deletedPermLinear K c (π_S ⟨g, hg⟩)⁻¹ q)
      change eV (g (eV.symm _)) = _ at hmul
      rw [hmul]
      rw [show ((u⁻¹ : Kˣ) • deletedPermLinear K c (π_S ⟨g, hg⟩)⁻¹ q) =
        ((u⁻¹ : Kˣ) : K) • deletedPermLinear K c (π_S ⟨g, hg⟩)⁻¹ q from rfl]
      rw [map_smul, ← LinearEquiv.coe_toEquiv]
      have hinv_id : ((deletedPermLinear K c (π_S ⟨g, hg⟩)).toEquiv)
          (deletedPermLinear K c (π_S ⟨g, hg⟩)⁻¹ q) = q := by
        change (deletedPermLinear K c (π_S ⟨g, hg⟩) * deletedPermLinear K c (π_S ⟨g, hg⟩)⁻¹) q = q
        rw [← map_mul, mul_inv_cancel, map_one]; rfl
      rw [hinv_id, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
  have hW_finrank : ∀ i j : Fin 2, Module.finrank K (W_sub i) = Module.finrank K (W_sub j) := by
    intro i j
    obtain ⟨g, hBi_eq⟩ := hB2_trans i j
    have hW_eq : g.1 '' (W_sub i : Set A) = (W_sub j : Set A) := by
      ext a
      have heq1 : (deletedPermLinear K c (π_S g)) '' (W2 i : Set _) = (W2 j : Set _) := by
        change (deletedPermLinear K c (π_S g)) '' (subFromFinset K (B2 i) : Set _) =
          (subFromFinset K (B2 j) : Set _)
        rw [← hBi_eq]; exact subFromFinset_map_perm (K := K) (B2 i) (π_S g)
      obtain ⟨u, hu⟩ := hπS_act g
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        have hq' : deletedPermLinear K c (π_S g) q ∈ W2 j :=
          (Set.ext_iff.1 heq1 _).1 ⟨q, hq, rfl⟩
        refine ⟨(u : K) • deletedPermLinear K c (π_S g) q, (W2 j).smul_mem _ hq', ?_⟩
        apply eV.injective
        change eV (eV.symm _) = eV (g.1 (eV.symm q))
        rw [eV.apply_symm_apply]; exact (hu q).symm
      · intro ha
        obtain ⟨q, hq, rfl⟩ := ha
        have h' : q ∈ (deletedPermLinear K c (π_S g)) '' (W2 i : Set _) :=
          (Set.ext_iff.1 heq1 q).2 hq
        obtain ⟨y, hy, hyq⟩ := h'
        refine ⟨eV.symm ((u⁻¹ : Kˣ) • y), ⟨_, (W2 i).smul_mem _ hy, rfl⟩, ?_⟩
        apply eV.injective
        change eV (g.1 (eV.symm _)) = eV (eV.symm q)
        rw [eV.apply_symm_apply]
        have hmul := hu ((u⁻¹ : Kˣ) • y)
        change eV (g.1 (eV.symm _)) = _ at hmul
        rw [hmul, show ((u⁻¹ : Kˣ) • y) = ((u⁻¹ : Kˣ) : K) • y from rfl, map_smul, hyq]
        rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
    obtain ⟨Lg, hLg_in⟩ : ∃ Lg : A ≃ₗ[K] A, Lg.toEquiv = g.1 := by
      have hg_gam : g.1 ∈ GammaL K A := by
        obtain ⟨y, hy⟩ := Subgroup.mem_map.1 (Eq.mp (congrArg (g.1 ∈ ·) hGA_eq) g.2)
        rw [← hy.2]; exact y.2
      have hcard1 : Nat.card (K ≃+* K) = 1 := card_ringAut_galoisField p one_ne_zero
      letI : Finite (K ≃+* K) := Finite.of_injective _ DFunLike.coe_injective
      letI : Fintype (K ≃+* K) := Fintype.ofFinite _
      obtain ⟨σk, ha', hs'⟩ := hg_gam
      have hσk : σk = RingEquiv.refl K := by
        haveI : Subsingleton (K ≃+* K) := Fintype.card_le_one_iff_subsingleton.1
          (by rw [← Nat.card_eq_fintype_card, hcard1])
        exact Subsingleton.elim _ _
      subst hσk
      let Lg : A ≃ₗ[K] A :=
        { toFun := g.1, map_add' := ha', map_smul' := fun r x => by exact hs' r x,
          invFun := g.1.symm, left_inv := g.1.left_inv, right_inv := g.1.right_inv }
      exact ⟨Lg, rfl⟩
    have hmap_eq : (W_sub i).map Lg.toLinearMap = W_sub j := by
      ext x
      change (∃ a ∈ W_sub i, Lg a = x) ↔ x ∈ W_sub j
      have := Set.ext_iff.1 hW_eq x
      change (∃ a ∈ W_sub i, g.1 a = x) ↔ x ∈ W_sub j at this
      simpa [← hLg_in] using this
    rw [← hmap_eq]
    exact (LinearEquiv.finrank_map_eq Lg (W_sub i)).symm
  refine c2_of_G_A_imprimitive ι ht πA
    (fun g σ gA gB hgA hgB h => (hcompat g σ gA gB hgA hgB h).1) ?_
  rw [← hGA_eq]
  exact ⟨2, W_sub, le_rfl, hW_ne, hW_finrank, hW_sup, hW_disj, hW_sub_perm⟩

private lemma deletedPerm_perm_to_c1_or_c2 {p m d : ℕ} [Fact p.Prime] (hd : 2 ≤ d)
    {G₀ : Subgroup (Perm (Fin m → ZMod p))}
    (hIrr : ∀ W : Submodule (ZMod p) (Fin m → ZMod p),
      (∀ g ∈ G₀, g '' (W : Set _) = (W : Set _)) → W = ⊥ ∨ W = ⊤)
    {b_ext : ℕ}
    [Nontrivial (Fin d → GaloisField p 1)] [Nontrivial (Fin b_ext → GaloisField p 1)]
    (ι : (Fin m → ZMod p) ≃+
      TensorProduct (GaloisField p 1) (Fin d → GaloisField p 1) (Fin b_ext → GaloisField p 1))
    (ht : IsTensorSemilinear (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (πA : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p 1) (Fin d → GaloisField p 1))
    (hcompat : ∀ (g : G₀.map (permCongrHom ι.toEquiv).toMonoidHom)
      (σ : GaloisField p 1 ≃+* GaloisField p 1)
      (gA : Perm (Fin d → GaloisField p 1)) (gB : Perm (Fin b_ext → GaloisField p 1))
      (hgA : gA ∈ GammaL (GaloisField p 1) (Fin d → GaloisField p 1))
      (hgB : gB ∈ GammaL (GaloisField p 1) (Fin b_ext → GaloisField p 1)),
      (∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField p 1] w) = (gA u) ⊗ₜ[GaloisField p 1] (gB w)) →
      (πA g : Perm (ℙ (GaloisField p 1) (Fin d → GaloisField p 1))) = projPerm ⟨gA, hgA⟩ ∧ True)
    {G_A : Subgroup (Perm (Fin d → GaloisField p 1))}
    (hGA_eq : G_A = ((πA.range.map (PGammaL _ _).subtype).comap
      (projHom (GaloisField p 1) (Fin d → GaloisField p 1))).map (GammaL _ _).subtype)
    {c : ℕ} (hc5 : 5 ≤ c)
    (eV : (Fin d → GaloisField p 1) ≃ₗ[GaloisField p 1] DeletedPermModule (GaloisField p 1) c)
    (π_S : G_A →* Perm (Fin c))
    (hπS_act : ∀ (g : G_A), ∃ u : (GaloisField p 1)ˣ,
      ∀ x : DeletedPermModule (GaloisField p 1) c,
        eV ((g : Perm _) (eV.symm x)) =
          (u : GaloisField p 1) • deletedPermLinear (GaloisField p 1) c (π_S g) x)
    (hnot_preprim : ¬ MulAction.IsPreprimitive π_S.range (Fin c)) :
    IsLinearlyImprimitive (K := ZMod p) G₀ ∨ (p ∣ c ∧ ∃ i₀ : Fin c, ∀ g : G_A, π_S g i₀ = i₀) := by
  classical
  let K := GaloisField p 1
  let P₀ := π_S.range
  have hc1 : ∀ (W_q : Submodule K (DeletedPermModule K c)), W_q ≠ ⊥ → W_q ≠ ⊤ →
      (∀ g : G_A, (deletedPermLinear K c (π_S g)) '' (W_q : Set _) = (W_q : Set _)) → False :=
    fun W_q hnb hnt hinv =>
      c1_deletedPerm_contradicts hIrr ι ht πA hcompat hGA_eq eV π_S hπS_act W_q hnb hnt hinv
  by_cases htrans : MulAction.IsPretransitive P₀ (Fin c)
  · have hblock : ∃ B₀ : Set (Fin c), MulAction.IsBlock P₀ B₀ ∧ ¬ B₀.Subsingleton ∧ B₀ ≠ Set.univ := by
      by_contra h
      push Not at h
      exact hnot_preprim
        { toIsPretransitive := htrans
          isTrivialBlock_of_isBlock := by
            intro B₀ hB₀
            by_cases hsub : B₀.Subsingleton
            · exact Or.inl hsub
            · exact Or.inr (h B₀ hB₀ (Set.not_subsingleton_iff.1 hsub)) }
    obtain ⟨B₀, hB₀_blk, hB₀_nsub, hB₀_nuniv⟩ := hblock
    let bfin : P₀ → Finset (Fin c) := fun σ => Finset.univ.filter fun x => (σ : Perm (Fin c))⁻¹ x ∈ B₀
    let T_sets : Finset (Finset (Fin c)) := Finset.univ.image bfin
    have hbfin_mem : ∀ (σ : P₀) x, x ∈ bfin σ ↔ (σ : Perm (Fin c))⁻¹ x ∈ B₀ := fun σ x => by
      simp [bfin]
    have hB₀_nt : B₀.Nontrivial := Set.not_subsingleton_iff.1 hB₀_nsub
    obtain ⟨x₀, hx₀⟩ := hB₀_nt.nonempty
    have hT_card_ge2 : 2 ≤ T_sets.card := by
      have hne_univ : ∃ y, y ∉ B₀ := by
        by_contra hall
        push Not at hall
        exact hB₀_nuniv (Set.eq_univ_iff_forall.2 hall)
      obtain ⟨y, hy⟩ := hne_univ
      obtain ⟨σ, hσ⟩ := htrans.exists_smul_eq x₀ y
      refine Finset.one_lt_card.2 ⟨bfin 1, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        bfin σ, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      intro heq
      have hy_in : y ∈ bfin σ := (hbfin_mem σ y).2 (by
        have hσx : (σ : Perm (Fin c)) x₀ = y := hσ
        rw [← hσx, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
        exact hx₀)
      rw [← heq] at hy_in
      exact hy ((hbfin_mem 1 y).1 hy_in)
    have hT_disj : ∀ S₁ ∈ T_sets, ∀ S₂ ∈ T_sets, S₁ ≠ S₂ → Disjoint S₁ S₂ := by
      rintro S₁ hS₁ S₂ hS₂ hne
      obtain ⟨σ₁, -, rfl⟩ := Finset.mem_image.1 hS₁
      obtain ⟨σ₂, -, rfl⟩ := Finset.mem_image.1 hS₂
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      rw [hbfin_mem] at hz₁ hz₂
      apply hne
      have hsm12 : (σ₂⁻¹ * σ₁) • B₀ = B₀ :=
        hB₀_blk.smul_eq_of_mem (g := σ₂⁻¹ * σ₁) hz₁ (by
          change ((σ₂ : Perm (Fin c))⁻¹ ((σ₁ : Perm (Fin c)) ((σ₁ : Perm (Fin c))⁻¹ z))) ∈ B₀
          simpa using hz₂)
      have hsm21 : (σ₁⁻¹ * σ₂) • B₀ = B₀ :=
        hB₀_blk.smul_eq_of_mem (g := σ₁⁻¹ * σ₂) hz₂ (by
          change ((σ₁ : Perm (Fin c))⁻¹ ((σ₂ : Perm (Fin c)) ((σ₂ : Perm (Fin c))⁻¹ z))) ∈ B₀
          simpa using hz₁)
      ext w
      simp only [hbfin_mem]
      constructor
      · intro hw
        have hmem : (σ₂⁻¹ * σ₁) • ((σ₁ : Perm (Fin c))⁻¹ w) ∈ B₀ := by
          rw [← hsm12]; exact Set.smul_mem_smul_set hw
        change (σ₂ : Perm (Fin c))⁻¹ ((σ₁ : Perm (Fin c)) ((σ₁ : Perm (Fin c))⁻¹ w)) ∈ B₀ at hmem
        simpa using hmem
      · intro hw
        have hmem : (σ₁⁻¹ * σ₂) • ((σ₂ : Perm (Fin c))⁻¹ w) ∈ B₀ := by
          rw [← hsm21]; exact Set.smul_mem_smul_set hw
        change (σ₁ : Perm (Fin c))⁻¹ ((σ₂ : Perm (Fin c)) ((σ₂ : Perm (Fin c))⁻¹ w)) ∈ B₀ at hmem
        simpa using hmem
    have hT_size : ∀ S ∈ T_sets, S.card = (bfin 1).card := by
      rintro S hS
      obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hS
      refine Finset.card_bij (fun x _ => (σ : Perm (Fin c))⁻¹ x)
        (fun x hx => (hbfin_mem 1 _).2 ((hbfin_mem σ x).1 hx))
        (fun _ _ _ _ h => (σ : Perm (Fin c))⁻¹.injective h)
        (fun y hy => ⟨(σ : Perm (Fin c)) y,
          (hbfin_mem σ _).2 (by simpa using (hbfin_mem 1 y).1 hy), by simp⟩)
    let s := (bfin 1).card
    have hs2 : 2 ≤ s := by
      obtain ⟨a, ha, b, hb, hab⟩ := hB₀_nt
      exact Finset.one_lt_card.2 ⟨a, (hbfin_mem 1 a).2 (by simpa using ha),
        b, (hbfin_mem 1 b).2 (by simpa using hb), hab⟩
    have hT_cover : ∀ x : Fin c, ∃ S ∈ T_sets, x ∈ S := by
      intro x
      obtain ⟨σ, hσ⟩ := htrans.exists_smul_eq x₀ x
      refine ⟨bfin σ, Finset.mem_image_of_mem _ (Finset.mem_univ _), (hbfin_mem σ x).2 ?_⟩
      have hσx : (σ : Perm (Fin c)) x₀ = x := hσ
      rw [← hσx, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
      exact hx₀
    have hT_perm : ∀ g : P₀, ∀ S ∈ T_sets, S.image (g : Perm (Fin c)) ∈ T_sets := by
      intro g S hS
      obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hS
      have heq : (bfin σ).image (g : Perm (Fin c)) = bfin (g * σ) := by
        ext z
        simp only [Finset.mem_image, hbfin_mem, mul_inv_rev, Perm.coe_mul]
        constructor
        · rintro ⟨w, hw, rfl⟩; simpa using hw
        · intro hz; exact ⟨(g : Perm (Fin c))⁻¹ z, hz, by simp⟩
      rw [heq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    let k := T_sets.card
    let eT : Fin k ≃ T_sets := (T_sets.equivFin).symm
    let B_idx : Fin k → Finset (Fin c) := fun j => (eT j).1
    have hB_mem : ∀ j, B_idx j ∈ T_sets := fun j => (eT j).2
    have hB_inj : Function.Injective B_idx := fun j₁ j₂ h => eT.injective (Subtype.ext h)
    have hB_disj : ∀ i j, i ≠ j → Disjoint (B_idx i) (B_idx j) := fun i j hij =>
      hT_disj _ (hB_mem i) _ (hB_mem j) (fun heq => hij (hB_inj heq))
    have hB_card : ∀ j, (B_idx j).card = s := fun j => hT_size _ (hB_mem j)
    have hB_cover : ∀ x : Fin c, ∃ j, x ∈ B_idx j := fun x => by
      obtain ⟨S, hS, hxS⟩ := hT_cover x
      exact ⟨eT.symm ⟨S, hS⟩, by simp [B_idx, hxS]⟩
    let W_b : Fin k → Submodule K (DeletedPermModule K c) := fun j => subFromFinset K (B_idx j)
    have hB_perm : ∀ g : G_A, ∃ τ : Perm (Fin k), ∀ j,
        (B_idx j).image (π_S g) = B_idx (τ j) := by
      intro g
      let pg : P₀ := ⟨π_S g, ⟨g, rfl⟩⟩
      let f_perm : Fin k → Fin k := fun j => eT.symm ⟨(B_idx j).image (pg : Perm (Fin c)),
        hT_perm pg (B_idx j) (hB_mem j)⟩
      have hf_inj : Function.Injective f_perm := fun j₁ j₂ h => by
        have h1 : (eT (f_perm j₁)).1 = (eT (f_perm j₂)).1 :=
          congrArg (fun z : Fin k => (eT z).1) h
        dsimp only [f_perm] at h1
        rw [eT.apply_symm_apply, eT.apply_symm_apply] at h1
        dsimp only at h1
        apply hB_inj
        ext x
        constructor <;> intro hx
        · have hx' : (pg : Perm (Fin c)) x ∈ (B_idx j₂).image (pg : Perm (Fin c)) := by
            rw [← h1]; exact Finset.mem_image_of_mem _ hx
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hx'
          exact (pg : Perm (Fin c)).injective hyx ▸ hy
        · have hx' : (pg : Perm (Fin c)) x ∈ (B_idx j₁).image (pg : Perm (Fin c)) := by
            rw [h1]; exact Finset.mem_image_of_mem _ hx
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hx'
          exact (pg : Perm (Fin c)).injective hyx ▸ hy
      let τ : Perm (Fin k) := Equiv.ofBijective f_perm ((Finite.injective_iff_bijective).1 hf_inj)
      refine ⟨τ, fun j => ?_⟩
      change (B_idx j).image (pg : Perm (Fin c)) = B_idx (f_perm j)
      change _ = (eT (f_perm j)).1
      simp [f_perm]
    have hW_perm : ∀ g : G_A, ∃ τ : Perm (Fin k), ∀ j,
        (deletedPermLinear K c (π_S g)) '' (W_b j : Set _) = (W_b (τ j) : Set _) := by
      intro g
      obtain ⟨τ, hτ⟩ := hB_perm g
      exact ⟨τ, fun j => by
        change (deletedPermLinear K c (π_S g)) '' (subFromFinset K (B_idx j) : Set _) =
          (subFromFinset K (B_idx (τ j)) : Set _)
        rw [subFromFinset_map_perm, hτ j]⟩
    by_cases hC2_cond : k = 2 ∧ p = 2 ∧ Odd s
    · obtain ⟨hk2, hp2, hs_odd⟩ := hC2_cond
      let e2 : Fin k ≃ Fin 2 := (Fin.castOrderIso hk2).toEquiv
      let B2 : Fin 2 → Finset (Fin c) := fun j => B_idx (e2.symm j)
      refine Or.inl (c2_deletedPerm_two_blocks hp2 hIrr ι ht πA hcompat hGA_eq (by omega) eV π_S
        htrans hπS_act B2 hs2 hs_odd
        (fun i j hij => hB_disj _ _ (fun h => hij (e2.symm.injective h)))
        (fun j => hB_card (e2.symm j))
        (fun x => by obtain ⟨j, hj⟩ := hB_cover x; exact ⟨e2 j, by simp [B2, hj]⟩)
        (fun g => by
          obtain ⟨τ₀, hτ₀⟩ := hB_perm g
          refine ⟨(e2.symm.trans τ₀).trans e2, fun j => ?_⟩
          change (B_idx (e2.symm j)).image (π_S g) = B_idx (e2.symm (e2 (τ₀ (e2.symm j))))
          rw [e2.symm_apply_apply, hτ₀])
        (fun i j => by
          obtain ⟨a_i, ha_i⟩ := Finset.card_pos.1 (by rw [hB_card (e2.symm i)]; omega : 0 < (B2 i).card)
          obtain ⟨a_j, ha_j⟩ := Finset.card_pos.1 (by rw [hB_card (e2.symm j)]; omega : 0 < (B2 j).card)
          obtain ⟨σ, hσ⟩ := htrans.exists_smul_eq a_i a_j
          obtain ⟨g, hg⟩ := σ.2
          refine ⟨g, ?_⟩
          have hb_i : B2 i ∈ T_sets := hB_mem (e2.symm i)
          have hb_img : (B2 i).image (π_S g) ∈ T_sets := hT_perm ⟨π_S g, ⟨g, rfl⟩⟩ _ hb_i
          have hmem_img : a_j ∈ (B2 i).image (π_S g) := by
            refine Finset.mem_image.2 ⟨a_i, ha_i, ?_⟩
            have : (σ : Perm (Fin c)) a_i = a_j := hσ
            rwa [← hg] at this
          by_contra hne
          exact Finset.disjoint_left.1 (hT_disj _ hb_img _ (hB_mem (e2.symm j)) hne) hmem_img ha_j))
    · let W_sum : Submodule K (DeletedPermModule K c) := ⨆ j : Fin k, W_b j
      have hW_ne_bot : W_sum ≠ ⊥ := by
        have h0 : W_b ⟨0, by omega⟩ ≠ ⊥ :=
          subFromFinset_ne_bot (K := K) (by omega : 3 ≤ c) (by rw [hB_card]; exact hs2)
        rw [Submodule.ne_bot_iff] at h0 ⊢
        obtain ⟨q, hq, hq0⟩ := h0
        exact ⟨q, Submodule.mem_iSup_of_mem ⟨0, by omega⟩ hq, hq0⟩
      have hW_inv : ∀ g : G_A, (deletedPermLinear K c (π_S g)) '' (W_sum : Set _) = (W_sum : Set _) := by
        intro g
        obtain ⟨τ, hτ⟩ := hW_perm g
        have himg : ∀ q ∈ W_sum, deletedPermLinear K c (π_S g) q ∈ W_sum := by
          intro q hq
          rw [Submodule.mem_iSup_iff_exists_finsupp] at hq
          obtain ⟨f, hf, rfl⟩ := hq
          rw [Finsupp.sum, map_sum]
          refine Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem (τ j) ?_
          exact (Set.ext_iff.1 (hτ j) _).1 ⟨f j, hf j, rfl⟩
        ext q
        constructor
        · rintro ⟨q₀, hq₀, rfl⟩; exact himg q₀ hq₀
        · intro hq
          have hin : (deletedPermLinear K c (π_S g)⁻¹) q ∈ W_sum := by
            change q ∈ (⨆ j : Fin k, W_b j) at hq
            rw [Submodule.mem_iSup_iff_exists_finsupp] at hq
            obtain ⟨f, hf, rfl⟩ := hq
            rw [Finsupp.sum, map_sum]
            refine Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem (τ⁻¹ j) ?_
            have hinv_eq : (deletedPermLinear K c (π_S g)⁻¹) (f j) ∈ W_b (τ⁻¹ j) := by
              have hmem' : f j ∈ (deletedPermLinear K c (π_S g)) '' (W_b (τ⁻¹ j) : Set _) := by
                rw [hτ (τ⁻¹ j)]; simpa using hf j
              obtain ⟨y, hy, hyf⟩ := hmem'
              have hyeq : (deletedPermLinear K c (π_S g)⁻¹) (f j) = y := by
                rw [← hyf]
                change (deletedPermLinear K c (π_S g)⁻¹ * deletedPermLinear K c (π_S g)) y = y
                rw [← map_mul, inv_mul_cancel, map_one]; rfl
              exact hyeq.symm ▸ hy
            exact hinv_eq
          refine ⟨_, hin, ?_⟩
          change (deletedPermLinear K c (π_S g) * deletedPermLinear K c (π_S g)⁻¹) q = q
          rw [← map_mul, mul_inv_cancel, map_one]; rfl
      have hW_ne_top : W_sum ≠ ⊤ := by
        let j₀ : Fin k := ⟨0, by omega⟩
        let j₁ : Fin k := ⟨1, by omega⟩
        have hj01 : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
        obtain ⟨a₀, ha₀⟩ := Finset.card_pos.1 (by rw [hB_card j₀]; omega : 0 < (B_idx j₀).card)
        obtain ⟨b₀, hb₀⟩ := Finset.card_pos.1 (by rw [hB_card j₁]; omega : 0 < (B_idx j₁).card)
        have hnot : mk_e K c a₀ b₀ ∉ W_sum := by
          intro hmem
          rw [Submodule.mem_iSup_iff_exists_finsupp] at hmem
          obtain ⟨f, hf, hfeq⟩ := hmem
          have hv : ∀ j, ∃ v : sumZeroSubmodule K c, (∀ i ∉ B_idx j, v.1 i = 0) ∧
              Submodule.Quotient.mk v = f j := fun j => hf j
          let V : Fin k → sumZeroSubmodule K c := fun j => Classical.choose (hv j)
          have hV_supp : ∀ j i, i ∉ B_idx j → (V j).1 i = 0 := fun j => (Classical.choose_spec (hv j)).1
          have hV_mk : ∀ j, Submodule.Quotient.mk (V j) = f j := fun j => (Classical.choose_spec (hv j)).2
          have hsum_mk : (Submodule.Quotient.mk (∑ j : Fin k, V j) : DeletedPermModule K c) =
              mk_e K c a₀ b₀ := by
            have hmk_sum : ∀ (T : Finset (Fin k)) (g : Fin k → sumZeroSubmodule K c),
                (Submodule.Quotient.mk (∑ j ∈ T, g j) : DeletedPermModule K c) =
                  ∑ j ∈ T, (Submodule.Quotient.mk (g j) : DeletedPermModule K c) := fun T g => by
              induction T using Finset.induction_on with
              | empty => simp [Submodule.Quotient.mk_zero]
              | @insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.Quotient.mk_add, ih]
            rw [hmk_sum Finset.univ V]
            simp_rw [hV_mk]
            rw [← hfeq]
            exact (Finsupp.sum_fintype f (fun _ x => x) (fun _ => rfl)).symm
          have hdiff : (Submodule.Quotient.mk (vec_e K c a₀ b₀ - ∑ j : Fin k, V j) :
              DeletedPermModule K c) = 0 := by
            change mk_e K c a₀ b₀ - (Submodule.Quotient.mk (∑ j : Fin k, V j) :
              DeletedPermModule K c) = 0
            rw [hsum_mk, sub_self]
          rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype] at hdiff
          obtain ⟨r, hr⟩ := hdiff
          have hsum_block : ∀ j : Fin k,
              (∑ i ∈ B_idx j, (vec_e K c a₀ b₀).1 i) = (s : K) * r := by
            intro j
            have h1 : ∑ i ∈ B_idx j, ((vec_e K c a₀ b₀).1 i - (∑ j' : Fin k, V j').1 i) =
                ∑ _i ∈ B_idx j, r := Finset.sum_congr rfl fun i _ => congrFun hr i
            rw [Finset.sum_const, hB_card j, nsmul_eq_mul, Finset.sum_sub_distrib] at h1
            have hV_sum : ∑ i ∈ B_idx j, (∑ j' : Fin k, V j').1 i = 0 := by
              have hval : ∀ i ∈ B_idx j, (∑ j' : Fin k, V j').1 i = (V j).1 i := by
                intro i hi
                rw [Submodule.coe_sum, Finset.sum_apply]
                exact Finset.sum_eq_single j (fun j' _ hj' => hV_supp j' i (fun hi' =>
                  (Finset.disjoint_left.1 (hB_disj j j' hj'.symm) hi hi')))
                  (fun hj => absurd (Finset.mem_univ j) hj)
              rw [Finset.sum_congr rfl hval]
              have hrest : ∑ i : Fin c, (V j).1 i = ∑ i ∈ B_idx j, (V j).1 i := by
                rw [← Finset.sum_subset (Finset.subset_univ (B_idx j)) fun i _ hi => hV_supp j i hi]
              rw [← hrest]
              exact (V j).2
            rw [hV_sum, sub_zero] at h1
            exact h1
          have ha_not1 : a₀ ∉ B_idx j₁ := Finset.disjoint_left.1 (hB_disj j₀ j₁ hj01) ha₀
          have hb_not0 : b₀ ∉ B_idx j₀ := Finset.disjoint_left.1 (hB_disj j₀ j₁ hj01).symm hb₀
          have hab : a₀ ≠ b₀ := fun h => hb_not0 (h ▸ ha₀)
          have h0_eq : (1 : K) = (s : K) * r := by
            have := hsum_block j₀
            have hs0 : ∑ i ∈ B_idx j₀, (vec_e K c a₀ b₀).1 i = 1 := by
              rw [Finset.sum_eq_single a₀]
              · simp [vec_e, hab]
              · intro i hi hia
                have hib : i ≠ b₀ := fun h => hb_not0 (h ▸ hi)
                simp [vec_e, hia, hib]
              · intro ha; exact absurd ha₀ ha
            rwa [hs0] at this
          have h1_eq : (-1 : K) = (s : K) * r := by
            have := hsum_block j₁
            have hs1 : ∑ i ∈ B_idx j₁, (vec_e K c a₀ b₀).1 i = -1 := by
              rw [Finset.sum_eq_single b₀]
              · simp [vec_e, hab.symm]
              · intro i hi hib
                have hia : i ≠ a₀ := fun h => ha_not1 (h ▸ hi)
                simp [vec_e, hia, hib]
              · intro hb; exact absurd hb₀ hb
            rwa [hs1] at this
          by_cases hk3 : 3 ≤ k
          · let j₂ : Fin k := ⟨2, by omega⟩
            have hj02 : j₀ ≠ j₂ := by simp [j₀, j₂, Fin.ext_iff]
            have hj12 : j₁ ≠ j₂ := by simp [j₁, j₂, Fin.ext_iff]
            have h2_eq : (0 : K) = (s : K) * r := by
              have := hsum_block j₂
              have hs2' : ∑ i ∈ B_idx j₂, (vec_e K c a₀ b₀).1 i = 0 := by
                refine Finset.sum_eq_zero fun i hi => ?_
                have hia : i ≠ a₀ := fun h => (Finset.disjoint_left.1 (hB_disj j₀ j₂ hj02) ha₀) (h ▸ hi)
                have hib : i ≠ b₀ := fun h => (Finset.disjoint_left.1 (hB_disj j₁ j₂ hj12) hb₀) (h ▸ hi)
                simp [vec_e, hia, hib]
              rwa [hs2'] at this
            exact one_ne_zero (h0_eq.trans h2_eq.symm)
          · have hk2 : k = 2 := by omega
            have htwo : (2 : K) = 0 := by
              have h12 : (1 : K) = (-1 : K) := h0_eq.trans h1_eq.symm
              calc (2 : K) = 1 + 1 := one_add_one_eq_two.symm
                _ = (-1) + 1 := by nth_rw 1 [h12]
                _ = 0 := neg_add_cancel 1
            have hp2 : p = 2 := by
              have hdvd2 : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).1 (by simpa using htwo)
              exact (Nat.dvd_prime Nat.prime_two).1 hdvd2 |>.resolve_left (Fact.out : p.Prime).ne_one
            have hs_even : Even s := by
              by_contra hodd
              rw [Nat.not_even_iff_odd] at hodd
              exact hC2_cond ⟨hk2, hp2, hodd⟩
            have hs0 : (s : K) = 0 := by
              obtain ⟨m₀, hm₀⟩ := hs_even
              rw [hm₀]
              push_cast
              calc (m₀ : K) + (m₀ : K) = (2 : K) * m₀ := (two_mul (m₀ : K)).symm
                _ = 0 := by rw [htwo, zero_mul]
            rw [hs0, zero_mul] at h0_eq
            exact one_ne_zero h0_eq
        intro htop
        exact hnot (htop ▸ Submodule.mem_top)
      exact False.elim (hc1 W_sum hW_ne_bot hW_ne_top hW_inv)
  · have hnot_tr : ∃ x₀ y₀ : Fin c, ∀ g ∈ P₀, (g : Perm (Fin c)) x₀ ≠ y₀ := by
      by_contra hall
      push Not at hall
      exact htrans ⟨fun x y => by obtain ⟨g, hg, hgx⟩ := hall x y; exact ⟨⟨g, hg⟩, hgx⟩⟩
    obtain ⟨x₀, y₀, hxy⟩ := hnot_tr
    let S : Finset (Fin c) := Finset.univ.filter fun z => ∃ g ∈ P₀, (g : Perm (Fin c)) x₀ = z
    have hx₀S : x₀ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, 1, P₀.one_mem, rfl⟩
    have hy₀S : y₀ ∉ S := fun h => by
      obtain ⟨_, g, hg, hgx⟩ := Finset.mem_filter.1 h
      exact hxy g hg hgx
    have hS_perm : ∀ σ ∈ P₀, S.image (σ : Perm (Fin c)) = S := by
      intro σ hσ
      ext z
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S]
      constructor
      · rintro ⟨w, ⟨g, hg, rfl⟩, rfl⟩
        exact ⟨σ * g, P₀.mul_mem hσ hg, rfl⟩
      · rintro ⟨g, hg, rfl⟩
        exact ⟨(σ⁻¹ : Perm (Fin c)) ((g : Perm (Fin c)) x₀), ⟨σ⁻¹ * g, P₀.mul_mem (P₀.inv_mem hσ) hg, rfl⟩,
          by simp⟩
    let Sc : Finset (Fin c) := Finset.univ \ S
    have hSc_perm : ∀ σ ∈ P₀, Sc.image (σ : Perm (Fin c)) = Sc := by
      intro σ hσ
      ext z
      simp only [Sc, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w, hw, rfl⟩
        intro hmem
        have : w ∈ S.image (σ⁻¹ : Perm (Fin c)) :=
          Finset.mem_image.2 ⟨(σ : Perm (Fin c)) w, hmem, by simp⟩
        rw [hS_perm σ⁻¹ (P₀.inv_mem hσ)] at this
        exact hw this
      · intro hz
        refine ⟨(σ⁻¹ : Perm (Fin c)) z, ?_, by simp⟩
        intro hmem
        have : z ∈ S.image (σ : Perm (Fin c)) :=
          Finset.mem_image.2 ⟨(σ⁻¹ : Perm (Fin c)) z, hmem, by simp⟩
        rw [hS_perm σ hσ] at this
        exact hz this
    by_cases hS2 : 2 ≤ S.card ∧ 2 ≤ Sc.card
    · refine False.elim (hc1 (subFromFinset K S) (subFromFinset_ne_bot (K := K) (by omega) hS2.1) ?_
        (fun g => by rw [subFromFinset_map_perm, hS_perm (π_S g) ⟨g, rfl⟩]))
      have hS2_1 := Finset.one_lt_card.1 hS2.1
      obtain ⟨x, hx, y, hy, hxy'⟩ := Finset.one_lt_card.1 hS2.2
      simp only [Sc, Finset.mem_sdiff, Finset.mem_univ, true_and] at hx hy
      intro htop
      exact subFromFinset_mk_e_not_mem_of_two hx₀S hx hy hxy' (htop ▸ Submodule.mem_top)
    · have hS1_or_Sc1 : S.card = 1 ∨ Sc.card = 1 := by
        have hsum : S.card + Sc.card = c := by
          have := Finset.card_sdiff_add_card_inter Finset.univ S
          rw [Finset.univ_inter, Finset.card_fin] at this
          change Sc.card + S.card = c at this
          omega
        have hSpos : 1 ≤ S.card := Finset.card_pos.2 ⟨x₀, hx₀S⟩
        have hScpos : 1 ≤ Sc.card := Finset.card_pos.2 ⟨y₀, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hy₀S⟩⟩
        omega
      have hfix : ∃ i₀ : Fin c, ∀ g : G_A, π_S g i₀ = i₀ := by
        rcases hS1_or_Sc1 with hS1 | hSc1
        · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.1 hS1
          refine ⟨i₀, fun g => ?_⟩
          have hmem : π_S g i₀ ∈ S := hS_perm (π_S g) ⟨g, rfl⟩ ▸
            Finset.mem_image_of_mem _ (by rw [hi₀]; exact Finset.mem_singleton_self _)
          rw [hi₀, Finset.mem_singleton] at hmem
          exact hmem
        · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.1 hSc1
          refine ⟨i₀, fun g => ?_⟩
          have hmem : π_S g i₀ ∈ Sc := hSc_perm (π_S g) ⟨g, rfl⟩ ▸
            Finset.mem_image_of_mem _ (by rw [hi₀]; exact Finset.mem_singleton_self _)
          rw [hi₀, Finset.mem_singleton] at hmem
          exact hmem
      by_cases hpc : p ∣ c
      · exact Or.inr ⟨hpc, hfix⟩
      · obtain ⟨i₀, hi₀⟩ := hfix
        let S_big : Finset (Fin c) := Finset.univ \ {i₀}
        have hSb_perm : ∀ σ ∈ P₀, S_big.image (σ : Perm (Fin c)) = S_big := by
          rintro σ ⟨g, rfl⟩
          ext z
          simp only [S_big, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ,
            Finset.mem_singleton, true_and]
          constructor
          · rintro ⟨w, hw, rfl⟩ hzi
            exact hw ((π_S g).injective (hzi.trans (hi₀ g).symm))
          · intro hz
            refine ⟨(π_S g)⁻¹ z, fun hinv => hz ?_, by simp⟩
            calc z = (π_S g) ((π_S g)⁻¹ z) := by simp
              _ = (π_S g) i₀ := by rw [hinv]
              _ = i₀ := hi₀ g
        have hSb_card : 2 ≤ S_big.card := by
          have := Finset.card_sdiff_add_card_inter Finset.univ ({i₀} : Finset (Fin c))
          rw [Finset.univ_inter, Finset.card_singleton, Finset.card_fin] at this
          change S_big.card + 1 = c at this
          omega
        obtain ⟨a₀, ha₀⟩ := Finset.card_pos.1 (by omega : 0 < S_big.card)
        have hi0_not : i₀ ∉ S_big := by simp [S_big]
        refine False.elim (hc1 (subFromFinset K S_big) (subFromFinset_ne_bot (K := K) (by omega) hSb_card)
          (fun htop => subFromFinset_mk_e_not_mem_of_not_dvd hpc ha₀ hi0_not (htop ▸ Submodule.mem_top))
          (fun g => by rw [subFromFinset_map_perm, hSb_perm (π_S g) ⟨g, rfl⟩]))

private lemma deletedPerm_X_GA_and_norm {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    {c : ℕ} (eV : A ≃ₗ[K] DeletedPermModule K c)
    {G_A : Subgroup (Perm A)} (π_S : G_A →* Perm (Fin c))
    (hπS_act : ∀ (g : G_A), ∃ u : Kˣ, ∀ x,
      eV ((g : Perm A) (eV.symm x)) = (u : K) • deletedPermLinear K c (π_S g) x)
    (hg_lin : ∀ (g : G_A) (r : K) (a : A), g.1 (r • a) = r • g.1 a)
    (hAc : alternatingGroup (Fin c) ≤ π_S.range)
    (φ_inv : alternatingGroup (Fin c) →* Perm A)
    (hφ_def : ∀ τ : alternatingGroup (Fin c),
      φ_inv τ = (permCongrHom eV.symm.toEquiv) (deletedPermLinear K c (τ : Perm (Fin c))).toEquiv)
    (hX_perf : ⁅φ_inv.range, φ_inv.range⁆ = φ_inv.range) :
    φ_inv.range ≤ G_A ∧ (φ_inv.range.subgroupOf G_A).Normal := by
  have hinv_act : ∀ (g : G_A) (u₀ : Kˣ)
      (hu₀ : ∀ x, eV ((g : Perm A) (eV.symm x)) = (u₀ : K) • deletedPermLinear K c (π_S g) x)
      (x : DeletedPermModule K c),
      eV (((g⁻¹ : G_A) : Perm A) (eV.symm x)) =
        ((u₀⁻¹ : Kˣ) : K) • deletedPermLinear K c (π_S g)⁻¹ x := fun g u₀ hu₀ x => by
    have h := hu₀ (eV (((g⁻¹ : G_A) : Perm A) (eV.symm x)))
    rw [eV.symm_apply_apply] at h
    have hgg : g.1 (((g⁻¹ : G_A) : Perm A) (eV.symm x)) = eV.symm x := by
      change (g.1 * (g⁻¹ : G_A).1) (eV.symm x) = eV.symm x
      have hm : (g.1 * (g⁻¹ : G_A).1) = 1 := congrArg (fun z : G_A => (z : Perm A)) (mul_inv_cancel g)
      rw [hm, Perm.one_apply]
    rw [hgg, eV.apply_symm_apply] at h
    have h1 := congrArg (deletedPermLinear K c (π_S g)⁻¹) h.symm
    rw [map_smul] at h1
    have hcomp : (deletedPermLinear K c (π_S g)⁻¹)
        (deletedPermLinear K c (π_S g) (eV (((g⁻¹ : G_A) : Perm A) (eV.symm x)))) =
        eV (((g⁻¹ : G_A) : Perm A) (eV.symm x)) := by
      change (deletedPermLinear K c (π_S g)⁻¹ * deletedPermLinear K c (π_S g)) _ = _
      rw [← map_mul, inv_mul_cancel, map_one]; rfl
    rw [hcomp] at h1
    have h2 := congrArg (fun z : DeletedPermModule K c => ((u₀⁻¹ : Kˣ) : K) • z) h1
    rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h2
    exact h2
  have hφ_g : ∀ (τ : alternatingGroup (Fin c)) (x : DeletedPermModule K c),
      eV (φ_inv τ (eV.symm x)) = deletedPermLinear K c (τ : Perm (Fin c)) x := fun τ x => by
    rw [hφ_def τ]
    simp [permCongrHom]
  have hφ_gi : ∀ (τ : alternatingGroup (Fin c)) (x : DeletedPermModule K c),
      eV ((φ_inv τ)⁻¹ (eV.symm x)) = deletedPermLinear K c (τ : Perm (Fin c))⁻¹ x := fun τ x => by
    rw [← map_inv φ_inv]
    exact hφ_g τ⁻¹ x
  have hφ_lin : ∀ (τ₀ : alternatingGroup (Fin c)) (r : K) (v : A),
      (φ_inv τ₀) (r • v) = r • (φ_inv τ₀) v := fun τ₀ r v => by
    rw [hφ_def τ₀]
    change eV.symm (deletedPermLinear K c (τ₀ : Perm (Fin c)) (eV (r • v))) =
      r • eV.symm (deletedPermLinear K c (τ₀ : Perm (Fin c)) (eV v))
    rw [eV.map_smul, (deletedPermLinear K c (τ₀ : Perm (Fin c))).map_smul, eV.symm.map_smul]
  have hX_GA : φ_inv.range ≤ G_A := by
    rw [← hX_perf, Subgroup.commutator_le]
    rintro a ⟨τ₁, rfl⟩ b ⟨τ₂, rfl⟩
    obtain ⟨g₁, hg₁⟩ := hAc τ₁.2
    obtain ⟨g₂, hg₂⟩ := hAc τ₂.2
    obtain ⟨u₁, hu₁⟩ := hπS_act g₁
    obtain ⟨u₂, hu₂⟩ := hπS_act g₂
    have hcomm_eq : (⁅g₁, g₂⁆ : G_A).1 = ⁅φ_inv τ₁, φ_inv τ₂⁆ := by
      apply Equiv.ext; intro u
      apply eV.injective
      rw [commutatorElement_def, commutatorElement_def]
      simp only [Subgroup.coe_mul]
      change eV ((g₁.1 * g₂.1 * (g₁⁻¹ : G_A).1 * (g₂⁻¹ : G_A).1) u) =
        eV ((φ_inv τ₁ * φ_inv τ₂ * (φ_inv τ₁)⁻¹ * (φ_inv τ₂)⁻¹) u)
      have s1 : eV (((g₂⁻¹ : G_A).1) u) =
          ((u₂⁻¹ : Kˣ) : K) • deletedPermLinear K c (π_S g₂)⁻¹ (eV u) := by
        nth_rw 1 [← eV.symm_apply_apply u]
        exact hinv_act g₂ u₂ hu₂ (eV u)
      have s2 : eV (((g₁⁻¹ : G_A).1) (((g₂⁻¹ : G_A).1) u)) =
          ((u₁⁻¹ * u₂⁻¹ : Kˣ) : K) •
            (deletedPermLinear K c (π_S g₁)⁻¹ * deletedPermLinear K c (π_S g₂)⁻¹) (eV u) := by
        nth_rw 1 [← eV.symm_apply_apply (((g₂⁻¹ : G_A).1) u)]
        rw [s1, eV.symm.map_smul, hg_lin, eV.map_smul, hinv_act g₁ u₁ hu₁,
          smul_smul, ← Units.val_mul, mul_comm u₂⁻¹ u₁⁻¹]
        rfl
      have s3 : eV (g₂.1 (((g₁⁻¹ : G_A).1) (((g₂⁻¹ : G_A).1) u))) =
          ((u₂ * (u₁⁻¹ * u₂⁻¹) : Kˣ) : K) •
            (deletedPermLinear K c (π_S g₂) * deletedPermLinear K c (π_S g₁)⁻¹ *
              deletedPermLinear K c (π_S g₂)⁻¹) (eV u) := by
        nth_rw 1 [← eV.symm_apply_apply (((g₁⁻¹ : G_A).1) (((g₂⁻¹ : G_A).1) u))]
        rw [s2, eV.symm.map_smul, hg_lin, eV.map_smul, hu₂, smul_smul, ← Units.val_mul,
          mul_comm (u₁⁻¹ * u₂⁻¹) u₂]
        rfl
      have s4 : eV (g₁.1 (g₂.1 (((g₁⁻¹ : G_A).1) (((g₂⁻¹ : G_A).1) u)))) =
          ((deletedPermLinear K c (π_S g₁) * deletedPermLinear K c (π_S g₂) *
            deletedPermLinear K c (π_S g₁)⁻¹ * deletedPermLinear K c (π_S g₂)⁻¹)) (eV u) := by
        nth_rw 1 [← eV.symm_apply_apply (g₂.1 (((g₁⁻¹ : G_A).1) (((g₂⁻¹ : G_A).1) u)))]
        rw [s3, eV.symm.map_smul, hg_lin, eV.map_smul, hu₁, smul_smul, ← Units.val_mul,
          mul_comm (u₂ * (u₁⁻¹ * u₂⁻¹)) u₁,
          show u₁ * (u₂ * (u₁⁻¹ * u₂⁻¹)) = 1 from by
            rw [mul_left_comm u₁ u₂, mul_inv_cancel_left, mul_inv_cancel],
          Units.val_one, one_smul]
        rfl
      have f1 : eV ((φ_inv τ₂)⁻¹ u) = deletedPermLinear K c (τ₂ : Perm (Fin c))⁻¹ (eV u) := by
        nth_rw 1 [← eV.symm_apply_apply u]
        exact hφ_gi τ₂ (eV u)
      have f2 : eV ((φ_inv τ₁)⁻¹ ((φ_inv τ₂)⁻¹ u)) =
          (deletedPermLinear K c (τ₁ : Perm (Fin c))⁻¹ *
            deletedPermLinear K c (τ₂ : Perm (Fin c))⁻¹) (eV u) := by
        nth_rw 1 [← eV.symm_apply_apply ((φ_inv τ₂)⁻¹ u)]
        rw [f1, hφ_gi τ₁]; rfl
      have f3 : eV (φ_inv τ₂ ((φ_inv τ₁)⁻¹ ((φ_inv τ₂)⁻¹ u))) =
          (deletedPermLinear K c (τ₂ : Perm (Fin c)) * deletedPermLinear K c (τ₁ : Perm (Fin c))⁻¹ *
            deletedPermLinear K c (τ₂ : Perm (Fin c))⁻¹) (eV u) := by
        nth_rw 1 [← eV.symm_apply_apply ((φ_inv τ₁)⁻¹ ((φ_inv τ₂)⁻¹ u))]
        rw [f2, hφ_g τ₂]; rfl
      have f4 : eV (φ_inv τ₁ (φ_inv τ₂ ((φ_inv τ₁)⁻¹ ((φ_inv τ₂)⁻¹ u)))) =
          (deletedPermLinear K c (τ₁ : Perm (Fin c)) * deletedPermLinear K c (τ₂ : Perm (Fin c)) *
            deletedPermLinear K c (τ₁ : Perm (Fin c))⁻¹ *
            deletedPermLinear K c (τ₂ : Perm (Fin c))⁻¹) (eV u) := by
        nth_rw 1 [← eV.symm_apply_apply (φ_inv τ₂ ((φ_inv τ₁)⁻¹ ((φ_inv τ₂)⁻¹ u)))]
        rw [f3, hφ_g τ₁]; rfl
      rw [Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, s4, hg₁, hg₂]
      change _ = eV ((φ_inv τ₁) ((φ_inv τ₂) ((φ_inv τ₁)⁻¹ ((φ_inv τ₂)⁻¹ u))))
      rw [f4]
    rw [← hcomm_eq]
    exact (⁅g₁, g₂⁆ : G_A).2
  have hX_norm : (φ_inv.range.subgroupOf G_A).Normal := by
    refine ⟨fun ⟨y, hyG⟩ hyX ⟨g, hgG⟩ => ?_⟩
    obtain ⟨τ, hτ⟩ := hyX
    obtain ⟨u, hu⟩ := hπS_act ⟨g, hgG⟩
    let τ' : alternatingGroup (Fin c) :=
      ⟨π_S ⟨g, hgG⟩ * τ.1 * (π_S ⟨g, hgG⟩)⁻¹, by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv,
          Equiv.Perm.mem_alternatingGroup.1 τ.2]
        group⟩
    refine ⟨τ', ?_⟩
    apply Equiv.ext; intro a
    apply eV.injective
    change eV (φ_inv τ' a) = eV ((g * y * g⁻¹) a)
    dsimp at hτ
    have hg_eval : ∀ v : A, eV (g v) = (u : K) • deletedPermLinear K c (π_S ⟨g, hgG⟩) (eV v) :=
      fun v => by
        have h1 := hu (eV v)
        rwa [eV.symm_apply_apply] at h1
    have hg_inv_eval : ∀ v : A, eV (g⁻¹ v) =
        ((u⁻¹ : Kˣ) : K) • deletedPermLinear K c (π_S ⟨g, hgG⟩)⁻¹ (eV v) := fun v => by
      have h1 := hinv_act ⟨g, hgG⟩ u hu (eV v)
      rwa [eV.symm_apply_apply] at h1
    have hy_eval : ∀ v : A, eV (y v) = deletedPermLinear K c τ.1 (eV v) := fun v => by
      rw [← hτ, hφ_def τ]
      change eV (eV.symm (deletedPermLinear K c τ.1 (eV v))) = _
      exact eV.apply_symm_apply _
    have hLHS : eV (φ_inv τ' a) =
        (deletedPermLinear K c (π_S ⟨g, hgG⟩) * deletedPermLinear K c τ.1 *
          deletedPermLinear K c (π_S ⟨g, hgG⟩)⁻¹) (eV a) := by
      rw [hφ_def τ']
      change eV (eV.symm (deletedPermLinear K c (π_S ⟨g, hgG⟩ * τ.1 * (π_S ⟨g, hgG⟩)⁻¹) (eV a))) = _
      rw [eV.apply_symm_apply, map_mul, map_mul]
    have hRHS : eV ((g * y * g⁻¹) a) =
        (deletedPermLinear K c (π_S ⟨g, hgG⟩) * deletedPermLinear K c τ.1 *
          deletedPermLinear K c (π_S ⟨g, hgG⟩)⁻¹) (eV a) := by
      rw [Perm.mul_apply, Perm.mul_apply, hg_eval, hy_eval, hg_inv_eval,
        (deletedPermLinear K c τ.1).map_smul, (deletedPermLinear K c (π_S ⟨g, hgG⟩)).map_smul,
        smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
      rfl
    exact hLHS.trans hRHS.symm
  exact ⟨hX_GA, hX_norm⟩

private lemma deletedPerm_alternating_to_F3 {p m d b_ext c : ℕ} [Fact p.Prime]
    (hb : 1 ≤ b_ext) (hbd : b_ext ≤ d) (hmd : 1 * (d * b_ext) = m)
    [Nontrivial (Fin d → GaloisField p 1)] [Nontrivial (Fin b_ext → GaloisField p 1)]
    {G₀ : Subgroup (Perm (Fin m → ZMod p))}
    (ι : (Fin m → ZMod p) ≃+
      TensorProduct (GaloisField p 1) (Fin d → GaloisField p 1) (Fin b_ext → GaloisField p 1))
    (ht : IsTensorSemilinear (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (πA : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p 1) (Fin d → GaloisField p 1))
    (πB : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p 1) (Fin b_ext → GaloisField p 1))
    (hcompat : ∀ (g : G₀.map (permCongrHom ι.toEquiv).toMonoidHom)
      (σ : GaloisField p 1 ≃+* GaloisField p 1)
      (gA : Perm (Fin d → GaloisField p 1)) (gB : Perm (Fin b_ext → GaloisField p 1))
      (hgA : gA ∈ GammaL (GaloisField p 1) (Fin d → GaloisField p 1))
      (hgB : gB ∈ GammaL (GaloisField p 1) (Fin b_ext → GaloisField p 1)),
      (∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField p 1] w) = (gA u) ⊗ₜ[GaloisField p 1] (gB w)) →
      (πA g : Perm (ℙ (GaloisField p 1) (Fin d → GaloisField p 1))) = projPerm ⟨gA, hgA⟩ ∧
      (πB g : Perm (ℙ (GaloisField p 1) (Fin b_ext → GaloisField p 1))) = projPerm ⟨gB, hgB⟩)
    (hBig : (p ^ 1) ^ (8 * d * b_ext) < Nat.card (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (hc7 : 7 ≤ c) (hc_dim : (¬ p ∣ c ∧ d = c - 1) ∨ (p ∣ c ∧ d = c - 2))
    (eV : (Fin d → GaloisField p 1) ≃ₗ[GaloisField p 1] DeletedPermModule (GaloisField p 1) c)
    {G_A : Subgroup (Perm (Fin d → GaloisField p 1))}
    (hGA_eq : G_A = ((πA.range.map (PGammaL _ _).subtype).comap
      (projHom (GaloisField p 1) (Fin d → GaloisField p 1))).map (GammaL _ _).subtype)
    (π_S : G_A →* Perm (Fin c))
    (hπS_act : ∀ (g : G_A), ∃ u : (GaloisField p 1)ˣ, ∀ x,
      eV ((g : Perm (Fin d → GaloisField p 1)) (eV.symm x)) =
        (u : GaloisField p 1) • deletedPermLinear (GaloisField p 1) c (π_S g) x)
    (hg_lin : ∀ (g : G_A) (r : GaloisField p 1) (a : Fin d → GaloisField p 1),
      g.1 (r • a) = r • g.1 a)
    (hGA_le : Nat.card G_A ≤ (p - 1) * Nat.card π_S.range)
    (hAc : alternatingGroup (Fin c) ≤ π_S.range) :
    IsInF3 G₀ := by
  classical
  let K := GaloisField p 1
  let A := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  let φ_inv : alternatingGroup (Fin c) →* Perm A :=
    { toFun := fun τ =>
        (permCongrHom eV.symm.toEquiv) (deletedPermLinear K c (τ : Perm (Fin c))).toEquiv
      map_one' := by
        apply Equiv.ext; intro a
        simp [permCongrHom]
      map_mul' := fun τ₁ τ₂ => by
        apply Equiv.ext; intro a
        simp [permCongrHom, LinearEquiv.trans_apply] }
  let X : Subgroup (Perm A) := φ_inv.range
  have hφ_inj : Function.Injective φ_inv := by
    intro τ₁ τ₂ h
    apply Subtype.ext
    apply deletedPermLinear_inj (K := K) hc7
    apply LinearEquiv.ext; intro x
    have heq := congrArg (fun q : Perm A => eV (q (eV.symm x))) h
    simpa [φ_inv, permCongrHom] using heq
  let eX_bij : Function.Bijective φ_inv.rangeRestrict :=
    ⟨fun a b h => hφ_inj (congrArg Subtype.val h), fun ⟨y, τ, hτ⟩ => ⟨τ, Subtype.ext hτ⟩⟩
  let φ_eqv : alternatingGroup (Fin c) ≃* X := MulEquiv.ofBijective φ_inv.rangeRestrict eX_bij
  let φ : X ≃* alternatingGroup (Fin c) := φ_eqv.symm
  have hφ_act : ∀ (g : X) (u : A),
      eV ((g : Perm A) u) = deletedPermLinear K c (φ g : Perm (Fin c)) (eV u) := by
    intro g u
    obtain ⟨τ, hτ⟩ := g.2
    have hg_eq : g = φ_eqv τ := Subtype.ext hτ.symm
    have hφg : φ g = τ := by rw [hg_eq]; exact φ_eqv.symm_apply_apply τ
    rw [hφg, ← hτ]
    simp [φ_inv, permCongrHom]
  have hX_perf : ⁅X, X⁆ = X := by
    have htop : ⁅(⊤ : Subgroup (alternatingGroup (Fin c))),
        (⊤ : Subgroup (alternatingGroup (Fin c)))⁆ = ⊤ := commutator_alternating_eq_top (by omega : 5 ≤ c)
    have hm := Subgroup.map_commutator (⊤ : Subgroup (alternatingGroup (Fin c)))
      (⊤ : Subgroup (alternatingGroup (Fin c))) φ_inv
    rw [htop] at hm
    have htop_map : (⊤ : Subgroup (alternatingGroup (Fin c))).map φ_inv = X := by
      ext y; simp [X, MonoidHom.mem_range]
    rw [htop_map] at hm
    exact hm.symm
  have hX_GL : X ≤ GLV K A := by
    rintro y ⟨τ, rfl⟩
    exact ⟨(eV.trans (deletedPermLinear K c (τ : Perm (Fin c)))).trans eV.symm, rfl⟩
  have hX_SL : X ≤ SLV K A := by
    rw [← hX_perf, Subgroup.commutator_le]
    intro a ha b hb
    obtain ⟨La, hLa⟩ := hX_GL ha
    obtain ⟨Lb, hLb⟩ := hX_GL hb
    refine ⟨La * Lb * La⁻¹ * Lb⁻¹, ?_, ?_⟩
    · change LinearEquiv.det (La * Lb * La⁻¹ * Lb⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv,
        mul_comm (LinearEquiv.det La) (LinearEquiv.det Lb)]
      group
    · apply Equiv.ext; intro x
      rw [← hLa, ← hLb, commutatorElement_def, ← map_inv, ← map_inv,
        ← map_mul, ← map_mul, ← map_mul]
  have hX_GA_norm :=
    deletedPerm_X_GA_and_norm eV π_S hπS_act hg_lin hAc φ_inv (fun _ => rfl) hX_perf
  have hX_GA : X ≤ G_A := hX_GA_norm.1
  have hX_norm : (X.subgroupOf G_A).Normal := hX_GA_norm.2
  have hX_gam : X ≤ GammaL K A := hX_GL.trans (GLV_le_GammaL K A)
  let H_X := (X.subgroupOf (GammaL K A)).map (projHom K A)
  have hHX_inj : ∀ x₁ x₂ : X,
      projHom K A ⟨x₁.1, hX_gam x₁.2⟩ = projHom K A ⟨x₂.1, hX_gam x₂.2⟩ → x₁ = x₂ := by
    intro x₁ x₂ heq
    have hker : (⟨x₂.1, hX_gam x₂.2⟩⁻¹ * ⟨x₁.1, hX_gam x₁.2⟩ : GammaL K A) ∈ (projHom K A).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, heq, inv_mul_cancel]
    rw [gammaL_ker_projHom_eq_scalars (by rw [Module.finrank_fin_fun]; omega)] at hker
    obtain ⟨u, hu⟩ := hker
    have hτ1 : φ (x₂⁻¹ * x₁) = 1 := by
      have hsc : ∀ z : DeletedPermModule K c,
          deletedPermLinear K c (φ (x₂⁻¹ * x₁) : Perm (Fin c)) z = (u : K) • z := by
        intro z
        rw [← eV.apply_symm_apply z, ← hφ_act (x₂⁻¹ * x₁) (eV.symm z), eV.apply_symm_apply]
        have hact_u : (x₂⁻¹ * x₁ : X).1 (eV.symm z) = (u : K) • eV.symm z := by
          have hval := congrArg (fun p : GammaL K A => (p : Perm A) (eV.symm z)) hu.symm
          exact hval
        rw [hact_u, map_smul, eV.apply_symm_apply]
      exact Subtype.ext (deletedPerm_scalar_eq_one (by omega : 5 ≤ c) hsc).1
    exact (eq_of_inv_mul_eq_one (φ.injective (hτ1.trans φ.map_one.symm))).symm
  let ψ_proj : alternatingGroup (Fin c) →* H_X :=
    { toFun := fun τ =>
        ⟨projHom K A ⟨φ_inv τ, hX_gam ⟨τ, rfl⟩⟩, ⟨⟨φ_inv τ, hX_gam ⟨τ, rfl⟩⟩, ⟨τ, rfl⟩, rfl⟩⟩
      map_one' := Subtype.ext (by
        change projHom K A ⟨φ_inv 1, hX_gam ⟨1, rfl⟩⟩ = 1
        rw [show (⟨φ_inv 1, hX_gam ⟨1, rfl⟩⟩ : GammaL K A) = 1 from Subtype.ext (map_one φ_inv),
          map_one])
      map_mul' := fun τ₁ τ₂ => Subtype.ext (by
        change projHom K A ⟨φ_inv (τ₁ * τ₂), hX_gam ⟨τ₁ * τ₂, rfl⟩⟩ =
          projHom K A ⟨φ_inv τ₁, hX_gam ⟨τ₁, rfl⟩⟩ * projHom K A ⟨φ_inv τ₂, hX_gam ⟨τ₂, rfl⟩⟩
        rw [show (⟨φ_inv (τ₁ * τ₂), hX_gam ⟨τ₁ * τ₂, rfl⟩⟩ : GammaL K A) =
          ⟨φ_inv τ₁, hX_gam ⟨τ₁, rfl⟩⟩ * ⟨φ_inv τ₂, hX_gam ⟨τ₂, rfl⟩⟩ from
          Subtype.ext (map_mul φ_inv τ₁ τ₂), map_mul]) }
  have hψ_bij : Function.Bijective ψ_proj := by
    refine ⟨fun τ₁ τ₂ h => ?_, ?_⟩
    · have heq := congrArg Subtype.val h
      have hsub := hHX_inj ⟨φ_inv τ₁, τ₁, rfl⟩ ⟨φ_inv τ₂, τ₂, rfl⟩ heq
      exact hφ_inj (congrArg Subtype.val hsub)
    · rintro ⟨_, ⟨g, hgX, rfl⟩⟩
      obtain ⟨τ, hτ⟩ := hgX
      refine ⟨τ, Subtype.ext ?_⟩
      exact congrArg (projHom K A) (Subtype.ext hτ)
  have hX_simp : IsSimpleGroup H_X := by
    have hAc_simp : IsSimpleGroup (alternatingGroup (Fin c)) :=
      alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
    let eH : alternatingGroup (Fin c) ≃* H_X := MulEquiv.ofBijective ψ_proj hψ_bij
    letI : IsSimpleGroup (alternatingGroup (Fin c)) := hAc_simp
    haveI : Nontrivial H_X := by
      obtain ⟨a, b, hab⟩ := (inferInstance : Nontrivial (alternatingGroup (Fin c))).exists_pair_ne
      exact ⟨⟨eH a, eH b, fun h => hab (eH.injective h)⟩⟩
    refine ⟨fun N hN => ?_⟩
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.comap eH.toMonoidHom) with hb | ht_eq
    · left; ext x
      have := Subgroup.ext_iff.1 hb (eH.symm x)
      simpa using this
    · right; ext x
      have := Subgroup.ext_iff.1 ht_eq (eH.symm x)
      simpa using this
  have hcard_HX : Nat.card H_X = Nat.card (alternatingGroup (Fin c)) :=
    Nat.card_congr (Equiv.ofBijective ψ_proj hψ_bij).symm
  have hperm_le : Nat.card π_S.range ≤ 2 * Nat.card (alternatingGroup (Fin c)) := by
    have h1 : Nat.card (Perm (Fin c)) = Nat.card (Equiv.Perm.sign (α := Fin c)).range *
        Nat.card (alternatingGroup (Fin c)) := by
      have hkm := Subgroup.card_eq_card_quotient_mul_card_subgroup (Equiv.Perm.sign (α := Fin c)).ker
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange (Equiv.Perm.sign (α := Fin c))).toEquiv] at hkm
      have hker_eq : (Equiv.Perm.sign (α := Fin c)).ker = alternatingGroup (Fin c) := by
        ext σ; simp [Equiv.Perm.mem_alternatingGroup]
      rwa [hker_eq] at hkm
    have h2 : Nat.card (Equiv.Perm.sign (α := Fin c)).range ≤ 2 := by
      have := Nat.card_le_card_of_injective _ (Equiv.Perm.sign (α := Fin c)).range.subtype_injective
      have hZ2 : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
      rwa [hZ2] at this
    have hsub : Nat.card π_S.range ≤ Nat.card (Perm (Fin c)) :=
      Nat.card_le_card_of_injective _ π_S.range.subtype_injective
    calc Nat.card π_S.range ≤ Nat.card (Perm (Fin c)) := hsub
      _ = Nat.card (Equiv.Perm.sign (α := Fin c)).range * Nat.card (alternatingGroup (Fin c)) := h1
      _ ≤ 2 * Nat.card (alternatingGroup (Fin c)) := Nat.mul_le_mul_right _ h2
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp_pos : 0 < p ^ 6 := pow_pos (by omega) 6
  have hlt_2p : 2 * (p - 1) < p ^ 6 := by
    have hp2_lt : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp2
    have hp2_le6 : p ^ 2 ≤ p ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
    calc 2 * (p - 1) < 2 * p := by omega
      _ ≤ p * p := hp2_lt
      _ = p ^ 2 := (sq p).symm
      _ ≤ p ^ 6 := hp2_le6
  have hHX_pos : 0 < Nat.card H_X := Nat.card_pos
  have hX_idx : Nat.card G_A < (p ^ 1) ^ 6 * Nat.card H_X := by
    rw [pow_one]
    calc Nat.card G_A ≤ (p - 1) * Nat.card π_S.range := hGA_le
      _ ≤ (p - 1) * (2 * Nat.card (alternatingGroup (Fin c))) := Nat.mul_le_mul_left _ hperm_le
      _ = 2 * (p - 1) * Nat.card H_X := by rw [hcard_HX]; ring
      _ < p ^ 6 * Nat.card H_X := Nat.mul_lt_mul_of_pos_right hlt_2p hHX_pos
  subst hGA_eq
  exact lift_X_to_F3 le_rfl (by omega : 3 ≤ d) hb hbd hmd ι ht πA πB hcompat
    hBig hX_GA hX_SL hX_norm hX_perf hX_simp hX_idx
    (Or.inr ⟨rfl, c, by omega, hc_dim, φ, eV, hφ_act⟩)

private lemma deletedPerm_handle_not_dvd (hPrimLit : PrimitiveLiterature)
    {p m d b_ext : ℕ} [Fact p.Prime] (hd8 : 8 ≤ d) (hb : 1 ≤ b_ext) (hbd : b_ext ≤ d)
    (hmd : 1 * (d * b_ext) = m)
    [Nontrivial (Fin d → GaloisField p 1)] [Nontrivial (Fin b_ext → GaloisField p 1)]
    {G₀ : Subgroup (Perm (Fin m → ZMod p))}
    (hIrr : ∀ W : Submodule (ZMod p) (Fin m → ZMod p),
      (∀ g ∈ G₀, g '' (W : Set _) = (W : Set _)) → W = ⊥ ∨ W = ⊤)
    (ι : (Fin m → ZMod p) ≃+
      TensorProduct (GaloisField p 1) (Fin d → GaloisField p 1) (Fin b_ext → GaloisField p 1))
    (ht : IsTensorSemilinear (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (πA : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p 1) (Fin d → GaloisField p 1))
    (πB : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p 1) (Fin b_ext → GaloisField p 1))
    (hcompat : ∀ (g : G₀.map (permCongrHom ι.toEquiv).toMonoidHom)
      (σ : GaloisField p 1 ≃+* GaloisField p 1)
      (gA : Perm (Fin d → GaloisField p 1)) (gB : Perm (Fin b_ext → GaloisField p 1))
      (hgA : gA ∈ GammaL (GaloisField p 1) (Fin d → GaloisField p 1))
      (hgB : gB ∈ GammaL (GaloisField p 1) (Fin b_ext → GaloisField p 1)),
      (∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField p 1] w) = (gA u) ⊗ₜ[GaloisField p 1] (gB w)) →
      (πA g : Perm (ℙ (GaloisField p 1) (Fin d → GaloisField p 1))) = projPerm ⟨gA, hgA⟩ ∧
      (πB g : Perm (ℙ (GaloisField p 1) (Fin b_ext → GaloisField p 1))) = projPerm ⟨gB, hgB⟩)
    (hBig : (p ^ 1) ^ (8 * d * b_ext) < Nat.card (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (hGA_big : (p ^ 1) ^ (7 * d) < Nat.card (((πA.range.map (PGammaL _ _).subtype).comap
      (projHom (GaloisField p 1) (Fin d → GaloisField p 1))).map (GammaL _ _).subtype))
    (c : ℕ) (hc7 : 7 ≤ c) (hcd : c ≤ d + 2)
    (hc_dim : (¬ p ∣ c ∧ d = c - 1) ∨ (p ∣ c ∧ d = c - 2))
    (eV : (Fin d → GaloisField p 1) ≃ₗ[GaloisField p 1] DeletedPermModule (GaloisField p 1) c)
    (hGA_norm : ∀ g : (((πA.range.map (PGammaL _ _).subtype).comap
      (projHom (GaloisField p 1) (Fin d → GaloisField p 1))).map (GammaL _ _).subtype),
      ∃ (u : (GaloisField p 1)ˣ) (σ : Perm (Fin c)), ∀ x,
        eV ((g : Perm _) (eV.symm x)) =
          (u : GaloisField p 1) • deletedPermLinear (GaloisField p 1) c σ x) :
    IsLinearlyImprimitive (K := ZMod p) G₀ ∨ IsInF3 G₀ ∨
      (p ∣ c ∧ d = c - 2 ∧ ∃ i₀ : Fin c, ∀ g : (((πA.range.map (PGammaL _ _).subtype).comap
        (projHom (GaloisField p 1) (Fin d → GaloisField p 1))).map (GammaL _ _).subtype),
        ∃ (u : (GaloisField p 1)ˣ) (σ : Perm (Fin c)),
          (∀ x, eV ((g : Perm _) (eV.symm x)) =
            (u : GaloisField p 1) • deletedPermLinear (GaloisField p 1) c σ x) ∧
          σ i₀ = i₀) := by
  classical
  let K := GaloisField p 1
  let A := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  let H_A := πA.range.map (PGammaL K A).subtype
  let G_A := (H_A.comap (projHom K A)).map (GammaL K A).subtype
  have hstep_body :
      IsLinearlyImprimitive (K := ZMod p) G₀ ∨ IsInF3 G₀ ∨
        (p ∣ c ∧ d = c - 2 ∧ ∃ i₀ : Fin c, ∀ g : G_A, ∃ (u : Kˣ) (σ : Perm (Fin c)),
          (∀ x, eV ((g : Perm A) (eV.symm x)) = (u : K) • deletedPermLinear K c σ x) ∧
          σ i₀ = i₀) := by
    have hσ_uniq : ∀ (u₁ u₂ : Kˣ) (σ₁ σ₂ : Perm (Fin c)),
        (∀ x, (u₁ : K) • deletedPermLinear K c σ₁ x = (u₂ : K) • deletedPermLinear K c σ₂ x) →
        σ₁ = σ₂ := by
      intro u₁ u₂ σ₁ σ₂ heq
      have hsc : ∀ x, deletedPermLinear K c (σ₂⁻¹ * σ₁) x = ((u₁⁻¹ * u₂ : Kˣ) : K) • x := by
        intro x
        rw [map_mul]
        change deletedPermLinear K c σ₂⁻¹ (deletedPermLinear K c σ₁ x) = _
        have h1 := heq x
        have hinv := congrArg (deletedPermLinear K c σ₂⁻¹) h1
        rw [map_smul, map_smul] at hinv
        have hcomp : deletedPermLinear K c σ₂⁻¹ (deletedPermLinear K c σ₂ x) = x := by
          change (deletedPermLinear K c σ₂⁻¹ * deletedPermLinear K c σ₂) x = x
          rw [← map_mul, inv_mul_cancel, map_one]; rfl
        rw [hcomp] at hinv
        have hinv' := congrArg (fun z : DeletedPermModule K c => ((u₂⁻¹ : Kˣ) : K) • z) hinv
        rw [smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, one_smul] at hinv'
        have h4 := congrArg (fun z : DeletedPermModule K c => ((u₁⁻¹ * u₂ : Kˣ) : K) • z) hinv'
        rw [smul_smul, ← Units.val_mul, show (u₁⁻¹ * u₂) * (u₂⁻¹ * u₁) = 1 from by group,
          Units.val_one, one_smul] at h4
        exact h4
      have := (deletedPerm_scalar_eq_one (by omega : 5 ≤ c) hsc).1
      exact (inv_mul_eq_one.1 this).symm
    have hg_lin : ∀ (g : G_A) (r : K) (a : A), g.1 (r • a) = r • g.1 a := fun g r a => by
      obtain ⟨u, σ, hu⟩ := hGA_norm g
      apply eV.injective
      have heq1 := hu (r • eV a)
      rw [map_smul, eV.symm_apply_apply] at heq1
      have heq2 := hu (eV a)
      rw [eV.symm_apply_apply] at heq2
      rw [heq1, map_smul, map_smul, smul_comm (u : K) r, ← heq2]
    let π_S : G_A →* Perm (Fin c) :=
      { toFun := fun g => Classical.choose (Classical.choose_spec (hGA_norm g))
        map_one' := by
          have h := Classical.choose_spec (Classical.choose_spec (hGA_norm 1))
          let u := Classical.choose (hGA_norm 1)
          let σ := Classical.choose (Classical.choose_spec (hGA_norm 1))
          exact hσ_uniq u 1 σ 1 fun x => by
            have hx := h x
            change eV ((1 : Perm A) (eV.symm x)) = (u : K) • deletedPermLinear K c σ x at hx
            rw [Perm.one_apply, eV.apply_symm_apply] at hx
            rw [← hx, map_one, Units.val_one, one_smul]; rfl
        map_mul' := fun g₁ g₂ => by
          have h12 := Classical.choose_spec (Classical.choose_spec (hGA_norm (g₁ * g₂)))
          have h1 := Classical.choose_spec (Classical.choose_spec (hGA_norm g₁))
          have h2 := Classical.choose_spec (Classical.choose_spec (hGA_norm g₂))
          let u12 := Classical.choose (hGA_norm (g₁ * g₂))
          let u1 := Classical.choose (hGA_norm g₁)
          let u2 := Classical.choose (hGA_norm g₂)
          let σ12 := Classical.choose (Classical.choose_spec (hGA_norm (g₁ * g₂)))
          let σ1 := Classical.choose (Classical.choose_spec (hGA_norm g₁))
          let σ2 := Classical.choose (Classical.choose_spec (hGA_norm g₂))
          exact hσ_uniq u12 (u1 * u2) σ12 (σ1 * σ2) fun x => by
            have heq := h12 x
            change eV (g₁.1 (g₂.1 (eV.symm x))) =
              (u12 : K) • deletedPermLinear K c σ12 x at heq
            have h1' : ∀ z, eV (g₁.1 (eV.symm z)) = (u1 : K) • deletedPermLinear K c σ1 z := h1
            have h2' : ∀ z, eV (g₂.1 (eV.symm z)) = (u2 : K) • deletedPermLinear K c σ2 z := h2
            rw [← eV.symm_apply_apply (g₂.1 (eV.symm x)), h2', eV.symm.map_smul, hg_lin, eV.map_smul,
              h1'] at heq
            rw [smul_smul, ← Units.val_mul, mul_comm u2 u1] at heq
            rw [map_mul]
            exact heq.symm }
    have hπS_act : ∀ (g : G_A), ∃ u : Kˣ, ∀ x,
        eV ((g : Perm A) (eV.symm x)) = (u : K) • deletedPermLinear K c (π_S g) x :=
      fun g => ⟨Classical.choose (hGA_norm g), Classical.choose_spec (Classical.choose_spec (hGA_norm g))⟩
    have hker_card : Nat.card π_S.ker ≤ p - 1 := by
      have hker_sub : ∀ g : π_S.ker, ∃ u : Kˣ, ∀ a : A, g.1.1 a = (u : K) • a := by
        rintro ⟨g, hg⟩
        obtain ⟨u, hu⟩ := hπS_act g
        rw [MonoidHom.mem_ker] at hg
        refine ⟨u, fun a => ?_⟩
        apply eV.injective
        have h1 := hu (eV a)
        rw [eV.symm_apply_apply, hg, map_one] at h1
        change eV (g.1 a) = (u : K) • eV a at h1
        rwa [← map_smul] at h1
      have hle : Nat.card π_S.ker ≤ Nat.card Kˣ := by
        refine Nat.card_le_card_of_injective (fun g => Classical.choose (hker_sub g)) ?_
        intro g₁ g₂ h
        have h' : Classical.choose (hker_sub g₁) = Classical.choose (hker_sub g₂) := h
        have hg1 := Classical.choose_spec (hker_sub g₁)
        have hg2 := Classical.choose_spec (hker_sub g₂)
        apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro a
        rw [hg1 a, hg2 a, h']
      rwa [card_units_galoisField_eq p 1 le_rfl, pow_one] at hle
    have hGA_le : Nat.card G_A ≤ (p - 1) * Nat.card π_S.range := by
      have hkm := Subgroup.card_eq_card_quotient_mul_card_subgroup π_S.ker
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange π_S).toEquiv, mul_comm] at hkm
      calc Nat.card G_A = Nat.card π_S.ker * Nat.card π_S.range := hkm
        _ ≤ (p - 1) * Nat.card π_S.range := Nat.mul_le_mul_right _ hker_card
    by_cases hAc : alternatingGroup (Fin c) ≤ π_S.range
    · exact Or.inr (Or.inl (deletedPerm_alternating_to_F3 hb hbd hmd ι ht πA πB hcompat hBig hc7
        hc_dim eV rfl π_S hπS_act hg_lin hGA_le hAc))
    · by_cases hprim : MulAction.IsPreprimitive π_S.range (Fin c)
      · exfalso
        have hps := hPrimLit.praegerSaxl (Fin c) π_S.range (by rw [Fintype.card_fin]; omega) hprim
          (by intro hgiant; exact hAc hgiant)
        rw [Fintype.card_fin] at hps
        have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
        have h4le : 4 ≤ p ^ 2 := by nlinarith
        have hpow_le : Nat.card G_A < p ^ (7 * d) := by
          have hexp : 1 + 2 * c ≤ 7 * d := by omega
          calc Nat.card G_A ≤ (p - 1) * Nat.card π_S.range := hGA_le
            _ < p * 4 ^ c := by
                have hppos : 0 < 4 ^ c := pow_pos (by norm_num) c
                calc (p - 1) * Nat.card π_S.range ≤ p * Nat.card π_S.range :=
                      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
                  _ < p * 4 ^ c := Nat.mul_lt_mul_of_pos_left hps (by omega)
            _ ≤ p * (p ^ 2) ^ c := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4le _)
            _ = p ^ (1 + 2 * c) := by rw [← pow_mul]; ring
            _ ≤ p ^ (7 * d) := Nat.pow_le_pow_right (by omega) hexp
        simpa using hGA_big.trans hpow_le
      · rcases deletedPerm_perm_to_c1_or_c2 (by omega) hIrr ι ht πA
            (fun g σ gA gB hgA hgB h => ⟨(hcompat g σ gA gB hgA hgB h).1, trivial⟩)
            rfl (by omega) eV π_S hπS_act hprim with hImp | ⟨hpc, i₀, hi₀⟩
        · exact Or.inl hImp
        · rcases hc_dim with ⟨hndvd, _⟩ | ⟨_, hcd2⟩
          · exact absurd hpc hndvd
          · refine Or.inr (Or.inr ⟨hpc, hcd2, i₀, fun g => ?_⟩)
            obtain ⟨u, hu⟩ := hπS_act g
            exact ⟨u, π_S g, hu, hi₀ g⟩
  exact hstep_body

private lemma deletedPerm_handle_perm_group (hPrimLit : PrimitiveLiterature)
    {p m d b_ext : ℕ} [Fact p.Prime] (hd8 : 8 ≤ d) (hb : 1 ≤ b_ext) (hbd : b_ext ≤ d)
    (hmd : 1 * (d * b_ext) = m)
    [Nontrivial (Fin d → GaloisField p 1)] [Nontrivial (Fin b_ext → GaloisField p 1)]
    {G₀ : Subgroup (Perm (Fin m → ZMod p))}
    (hIrr : ∀ W : Submodule (ZMod p) (Fin m → ZMod p),
      (∀ g ∈ G₀, g '' (W : Set _) = (W : Set _)) → W = ⊥ ∨ W = ⊤)
    (ι : (Fin m → ZMod p) ≃+
      TensorProduct (GaloisField p 1) (Fin d → GaloisField p 1) (Fin b_ext → GaloisField p 1))
    (ht : IsTensorSemilinear (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (πA : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p 1) (Fin d → GaloisField p 1))
    (πB : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p 1) (Fin b_ext → GaloisField p 1))
    (hcompat : ∀ (g : G₀.map (permCongrHom ι.toEquiv).toMonoidHom)
      (σ : GaloisField p 1 ≃+* GaloisField p 1)
      (gA : Perm (Fin d → GaloisField p 1)) (gB : Perm (Fin b_ext → GaloisField p 1))
      (hgA : gA ∈ GammaL (GaloisField p 1) (Fin d → GaloisField p 1))
      (hgB : gB ∈ GammaL (GaloisField p 1) (Fin b_ext → GaloisField p 1)),
      (∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField p 1] w) = (gA u) ⊗ₜ[GaloisField p 1] (gB w)) →
      (πA g : Perm (ℙ (GaloisField p 1) (Fin d → GaloisField p 1))) = projPerm ⟨gA, hgA⟩ ∧
      (πB g : Perm (ℙ (GaloisField p 1) (Fin b_ext → GaloisField p 1))) = projPerm ⟨gB, hgB⟩)
    (hBig : (p ^ 1) ^ (8 * d * b_ext) < Nat.card (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (hGA_big : (p ^ 1) ^ (7 * d) < Nat.card (((πA.range.map (PGammaL _ _).subtype).comap
      (projHom (GaloisField p 1) (Fin d → GaloisField p 1))).map (GammaL _ _).subtype)) :
    ∀ c : ℕ, 8 ≤ c → c ≤ d + 2 → ((¬ p ∣ c ∧ d = c - 1) ∨ (p ∣ c ∧ d = c - 2)) →
      ∀ (eV : (Fin d → GaloisField p 1) ≃ₗ[GaloisField p 1] DeletedPermModule (GaloisField p 1) c),
      (∀ g : (((πA.range.map (PGammaL _ _).subtype).comap
        (projHom (GaloisField p 1) (Fin d → GaloisField p 1))).map (GammaL _ _).subtype),
        ∃ (u : (GaloisField p 1)ˣ) (σ : Perm (Fin c)), ∀ x,
          eV ((g : Perm _) (eV.symm x)) =
            (u : GaloisField p 1) • deletedPermLinear (GaloisField p 1) c σ x) →
      IsLinearlyImprimitive (K := ZMod p) G₀ ∨ IsInF3 G₀ := by
  intro c hc8 hcd hc_dim eV hGA_norm
  let K := GaloisField p 1
  let A := Fin d → K
  rcases deletedPerm_handle_not_dvd hPrimLit hd8 hb hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
      c (by omega) hcd hc_dim eV hGA_norm with hImp | hF3 | ⟨hpc, hcd2, i₀, hi₀⟩
  · exact Or.inl hImp
  · exact Or.inr hF3
  · obtain ⟨e_drop, he_drop⟩ := deletedPerm_drop_fixed (by omega : 5 ≤ c) hpc i₀
    let eV' : A ≃ₗ[K] DeletedPermModule K (c - 1) := eV.trans e_drop
    have hndvd' : ¬ p ∣ (c - 1) := by
      intro hdvd
      have : p ∣ c - (c - 1) := Nat.dvd_sub hpc hdvd
      have hsub1 : c - (c - 1) = 1 := by omega
      rw [hsub1] at this
      exact (Fact.out : p.Prime).not_dvd_one this
    have hGA_norm' : ∀ g : (((πA.range.map (PGammaL K A).subtype).comap
        (projHom K A)).map (GammaL K A).subtype),
        ∃ (u : Kˣ) (σ' : Perm (Fin (c - 1))), ∀ x,
          eV' ((g : Perm A) (eV'.symm x)) =
            (u : K) • deletedPermLinear K (c - 1) σ' x := by
      intro g
      obtain ⟨u, σ, hu, hσ_fix⟩ := hi₀ g
      obtain ⟨σ', hσ'⟩ := he_drop σ hσ_fix
      refine ⟨u, σ', fun x => ?_⟩
      change e_drop (eV (g.1 (eV.symm (e_drop.symm x)))) = _
      rw [hu (e_drop.symm x), map_smul, hσ', e_drop.apply_symm_apply]
    rcases deletedPerm_handle_not_dvd hPrimLit hd8 hb hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        (c - 1) (by omega) (by omega) (Or.inl ⟨hndvd', by omega⟩) eV' hGA_norm' with
      hImp | hF3 | ⟨hpc', -⟩
    · exact Or.inl hImp
    · exact Or.inr hF3
    · exact absurd hpc' hndvd'

private lemma deletedPerm_sub_alt_or_red (hPrimLit : PrimitiveLiterature)
    {p m f d b_ext : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd8 : 8 ≤ d)
    (hb : 1 ≤ b_ext) (hbd : b_ext ≤ d) (hmd : f * (d * b_ext) = m)
    [Nontrivial (Fin d → GaloisField p f)] [Nontrivial (Fin b_ext → GaloisField p f)]
    {G₀ : Subgroup (Perm (Fin m → ZMod p))}
    (hIrr : ∀ W : Submodule (ZMod p) (Fin m → ZMod p),
      (∀ g ∈ G₀, g '' (W : Set _) = (W : Set _)) → W = ⊥ ∨ W = ⊤)
    (ι : (Fin m → ZMod p) ≃+
      TensorProduct (GaloisField p f) (Fin d → GaloisField p f) (Fin b_ext → GaloisField p f))
    (ht : IsTensorSemilinear (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (πA : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p f) (Fin d → GaloisField p f))
    (πB : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p f) (Fin b_ext → GaloisField p f))
    (hcompat : ∀ (g : G₀.map (permCongrHom ι.toEquiv).toMonoidHom)
      (σ : GaloisField p f ≃+* GaloisField p f)
      (gA : Perm (Fin d → GaloisField p f)) (gB : Perm (Fin b_ext → GaloisField p f))
      (hgA : gA ∈ GammaL (GaloisField p f) (Fin d → GaloisField p f))
      (hgB : gB ∈ GammaL (GaloisField p f) (Fin b_ext → GaloisField p f)),
      (∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField p f] w) = (gA u) ⊗ₜ[GaloisField p f] (gB w)) →
      (πA g : Perm (ℙ (GaloisField p f) (Fin d → GaloisField p f))) = projPerm ⟨gA, hgA⟩ ∧
      (πB g : Perm (ℙ (GaloisField p f) (Fin b_ext → GaloisField p f))) = projPerm ⟨gB, hgB⟩)
    (hBig : (p ^ f) ^ (8 * d * b_ext) < Nat.card (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (hGA_big : (p ^ f) ^ (7 * d) < Nat.card (((πA.range.map (PGammaL _ _).subtype).comap
      (projHom (GaloisField p f) (Fin d → GaloisField p f))).map (GammaL _ _).subtype))
    {M : Subgroup (Perm (Fin d → GaloisField p f))}
    (hGAM : (((πA.range.map (PGammaL _ _).subtype).comap
      (projHom (GaloisField p f) (Fin d → GaloisField p f))).map (GammaL _ _).subtype) ≤ M)
    (hClassS : IsAschbacherClassS p f d M) :
    IsLinearlyImprimitive (K := ZMod p) G₀ ∨ IsInF3 G₀ := by
  classical
  let K := GaloisField p f
  let A := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Nontrivial A := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  let H_A := πA.range.map (PGammaL K A).subtype
  let G_A := (H_A.comap (projHom K A)).map (GammaL K A).subtype
  rcases hPrimLit.liebeckClassS p f d M hf (by omega) hClassS with hsmall |
    ⟨hf1, c, hc5, hc_dim, S_mat, hSM, hS_norm, φ, eV, heV⟩
  · exfalso
    have hproj_le : (G_A.subgroupOf (GammaL K A)).map (projHom K A) ≤
        (M.subgroupOf (GammaL K A)).map (projHom K A) := by
      rintro x ⟨⟨g, hg⟩, hgGA, rfl⟩
      exact ⟨⟨g, hg⟩, hGAM hgGA, rfl⟩
    have hcard_proj : Nat.card ((G_A.subgroupOf (GammaL K A)).map (projHom K A)) ≤
        Nat.card ((M.subgroupOf (GammaL K A)).map (projHom K A)) :=
      Nat.card_le_card_of_injective (fun x => ⟨x.1, hproj_le x.2⟩)
        (fun a b h => Subtype.ext (congrArg
          (fun z : (M.subgroupOf (GammaL K A)).map (projHom K A) => (z : Perm (ℙ K A))) h))
    have hGA_le_gam : G_A ≤ GammaL K A := by
      rintro g ⟨y, -, rfl⟩; exact y.2
    have hGA_bound := card_subgroup_GammaL_le_mul_proj (K := K) (V := A)
      (by rw [Module.finrank_fin_fun]; omega) hGA_le_gam
    have hKcard : Fintype.card K = p ^ f := by
      rw [Fintype.card_eq_nat_card, GaloisField.card p f (by omega)]
    have hq_pos : 0 < p ^ f := pow_pos (Fact.out : p.Prime).pos f
    have hGA_lt : Nat.card G_A < (p ^ f) ^ (7 * d) := by
      have hpow : 3 * d + 1 ≤ 7 * d := by omega
      calc Nat.card G_A
          ≤ (Fintype.card K - 1) * Nat.card ((G_A.subgroupOf (GammaL K A)).map (projHom K A)) := hGA_bound
        _ ≤ (p ^ f - 1) * Nat.card ((M.subgroupOf (GammaL K A)).map (projHom K A)) := by
            rw [hKcard]; exact Nat.mul_le_mul_left _ hcard_proj
        _ ≤ (p ^ f) * Nat.card ((M.subgroupOf (GammaL K A)).map (projHom K A)) :=
            Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ < (p ^ f) * (p ^ f) ^ (3 * d) := Nat.mul_lt_mul_of_pos_left hsmall hq_pos
        _ = (p ^ f) ^ (3 * d + 1) := by ring
        _ ≤ (p ^ f) ^ (7 * d) := Nat.pow_le_pow_right hq_pos hpow
    exact absurd hGA_big (not_lt_of_gt hGA_lt)
  · subst hf1
    have hGA_norm : ∀ g : G_A, ∃ (u : Kˣ) (σ : Perm (Fin c)), ∀ x,
        eV ((g : Perm A) (eV.symm x)) = (u : K) • deletedPermLinear K c σ x := by
      intro g
      have hgM : g.1 ∈ M := hGAM g.2
      have hg_gam : g.1 ∈ GammaL K A := by
        obtain ⟨y, -, hy⟩ := Subgroup.mem_map.1 g.2
        rw [← hy]; exact y.2
      have hσ_id : ∀ σ : K ≃+* K, σ = RingEquiv.refl K := fun σ => by
        have hcard1 : Nat.card (K ≃+* K) = 1 := card_ringAut_galoisField p one_ne_zero
        letI : Finite (K ≃+* K) := Finite.of_injective _ DFunLike.coe_injective
        letI : Fintype (K ≃+* K) := Fintype.ofFinite _
        haveI : Subsingleton (K ≃+* K) := Fintype.card_le_one_iff_subsingleton.1
          (by rw [← Nat.card_eq_fintype_card, hcard1])
        exact Subsingleton.elim _ _
      obtain ⟨σ, ha, hs⟩ := hg_gam
      rw [hσ_id σ] at hs
      let Lg : A ≃ₗ[K] A :=
        { toFun := g.1, map_add' := ha, map_smul' := fun r x => by exact hs r x,
          invFun := g.1.symm, left_inv := g.1.left_inv, right_inv := g.1.right_inv }
      let L_del : DeletedPermModule K c ≃ₗ[K] DeletedPermModule K c :=
        (eV.symm.trans Lg).trans eV
      refine deletedPerm_normalizer_hom (K := K) (by omega : 7 ≤ c) L_del fun τ => ?_
      let s := (φ.symm τ : S_mat)
      have hs_S : s.1 ∈ S_mat := s.2
      have hconj : g.1 * s.1 * g.1⁻¹ ∈ S_mat :=
        hS_norm.conj_mem ⟨s.1, (hSM hs_S).1⟩ hs_S ⟨g.1, hgM⟩
      let τ' := φ ⟨g.1 * s.1 * g.1⁻¹, hconj⟩
      refine ⟨τ', ?_⟩
      apply LinearMap.ext; intro x
      have h1 := heV s (eV.symm x)
      have h2 := heV ⟨g.1 * s.1 * g.1⁻¹, hconj⟩ (Lg (eV.symm x))
      have hφs : φ s = τ := φ.apply_symm_apply τ
      rw [hφs] at h1
      change L_del (deletedPermLinear K c (τ : Perm (Fin c)) (L_del.symm x)) =
        deletedPermLinear K c (τ' : Perm (Fin c)) x
      change eV (g.1 (eV.symm (deletedPermLinear K c (τ : Perm (Fin c)) (eV (Lg.symm (eV.symm x)))))) = _
      have h1' := heV s (Lg.symm (eV.symm x))
      rw [hφs] at h1'
      rw [← h1', eV.symm_apply_apply]
      have hLg_inv : Lg.symm (eV.symm x) = g.1⁻¹ (eV.symm x) := rfl
      rw [hLg_inv]
      have h2' := heV ⟨g.1 * s.1 * g.1⁻¹, hconj⟩ (eV.symm x)
      rw [eV.apply_symm_apply] at h2'
      rw [← h2']
      simp [Perm.mul_apply]
    exact deletedPerm_handle_perm_group hPrimLit hd8 hb hbd hmd hIrr ι ht πA πB hcompat hBig
      hGA_big c (by omega) (by omega) hc_dim eV hGA_norm

/-! ### Part 3b-B: Remaining `F-HA'` reduction (`C₃`, `C₄`, `C₅`, `C₈`) and main induction -/

lemma card_GammaL_lt_pow_succ {p f d : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd : 1 ≤ d) :
    Nat.card (GammaL (GaloisField p f) (Fin d → GaloisField p f)) < (p ^ f) ^ (d * d + 1) := by
  let K := GaloisField p f
  let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, hd⟩)⟩⟩
  have hq2 : 2 ≤ p ^ f := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ f := Nat.pow_le_pow_right (by omega) hf
  have hqpos : 0 < p ^ f := by omega
  by_cases hd1 : d = 1
  · subst hd1
    have hgam := card_GammaL_le (p := p) (f := f) (d := 1) hf le_rfl
    have hf_lt : f < p ^ f := by
      have := le_prime_pow_sub_one (Fact.out : p.Prime).two_le hf
      omega
    simp only [mul_one, pow_one] at hgam
    have h1lt : f * (p ^ f - 1) < (p ^ f) * (p ^ f) := by
      calc f * (p ^ f - 1) ≤ (p ^ f) * (p ^ f - 1) := Nat.mul_le_mul_right _ hf_lt.le
        _ < (p ^ f) * (p ^ f) := Nat.mul_lt_mul_of_pos_left (by omega) hqpos
    have hpow : (p ^ f) ^ (1 * 1 + 1) = (p ^ f) * (p ^ f) := by ring
    exact hpow ▸ lt_of_le_of_lt hgam h1lt
  · have hd2 : 2 ≤ d := by omega
    have hbound := card_subgroup_GammaL_le_mul_proj (K := K) (V := V)
      (by rw [Module.finrank_fin_fun]; exact hd2) (le_rfl : GammaL K V ≤ GammaL K V)
    have hKcard : Fintype.card K = p ^ f := by
      rw [Fintype.card_eq_nat_card, GaloisField.card p f (by omega)]
    have hsub_pg : ((GammaL K V).subgroupOf (GammaL K V)).map (projHom K V) ≤ PGammaL K V := by
      rintro _ ⟨g, -, rfl⟩
      rw [PGammaL_eq_range]
      exact ⟨g, rfl⟩
    have hpg : Nat.card (((GammaL K V).subgroupOf (GammaL K V)).map (projHom K V)) ≤
        Nat.card (PGammaL K V) :=
      Nat.card_le_card_of_injective (Subgroup.inclusion hsub_pg)
        (Subgroup.inclusion_injective hsub_pg)
    have hpg_lt : Nat.card (PGammaL K V) < (p ^ f) ^ (d * d) :=
      card_PGammaL_lt_pow (p := p) (f := f) (d := d) hf hd2
    calc Nat.card (GammaL K V)
        ≤ (Fintype.card K - 1) *
            Nat.card (((GammaL K V).subgroupOf (GammaL K V)).map (projHom K V)) := hbound
      _ ≤ (p ^ f - 1) * Nat.card (PGammaL K V) := by
          rw [hKcard]; exact Nat.mul_le_mul_left _ hpg
      _ ≤ (p ^ f) * Nat.card (PGammaL K V) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ < (p ^ f) * (p ^ f) ^ (d * d) := Nat.mul_lt_mul_of_pos_left hpg_lt hqpos
      _ = (p ^ f) ^ (d * d + 1) := by ring

lemma perm_map_zero_of_add {A : Type*} [AddCommGroup A] (g : Perm A)
    (ha : ∀ x y : A, g (x + y) = g x + g y) : g 0 = 0 :=
  add_left_cancel (by have h := ha 0 0; rw [add_zero] at h; rw [← h, add_zero])

private lemma isTensorSemilinear_of_add_split {K A B : Type*} [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    {G_ext : Subgroup (Perm (TensorProduct K A B))}
    (hadd : ∀ g ∈ G_ext, ∀ x y : TensorProduct K A B, g (x + y) = g x + g y)
    (hsplit : ∀ g ∈ G_ext, ∃ (σ : K ≃+* K) (gA : Perm A) (gB : Perm B),
      (∀ x y, gA (x + y) = gA x + gA y) ∧ (∀ (c : K) x, gA (c • x) = σ c • gA x) ∧
      (∀ x y, gB (x + y) = gB x + gB y) ∧ (∀ (c : K) x, gB (c • x) = σ c • gB x) ∧
      ∀ u w, (g : Perm _) (u ⊗ₜ[K] w) = (gA u) ⊗ₜ[K] (gB w)) :
    IsTensorSemilinear G_ext := by
  refine ⟨fun g hg => ?_, hsplit⟩
  obtain ⟨σ, gA, gB, _, hsA, _, _, heq⟩ := hsplit g hg
  refine ⟨σ, hadd g hg, fun c x => ?_⟩
  induction x using TensorProduct.inductionOn with
  | tmul u w => rw [TensorProduct.smul_tmul', heq, hsA, ← TensorProduct.smul_tmul', heq]
  | add a b ha hb => rw [smul_add, hadd g hg, hadd g hg, ha, hb, smul_add]

private noncomputable def semilinearMatrixPerm {K : Type*} [Field K] {n : ℕ}
    (σ : K ≃+* K) (A B : Fin n → Fin n → K)
    (hAB : ∀ l i, ∑ j : Fin n, σ.symm (A l j) * B j i = if l = i then 1 else 0)
    (hBA : ∀ l i, ∑ j : Fin n, σ (B l j) * A j i = if l = i then 1 else 0) :
    Perm (Fin n → K) where
  toFun v i := ∑ j : Fin n, σ (v j) * A j i
  invFun v i := ∑ j : Fin n, σ.symm (v j) * B j i
  left_inv v := funext fun i => by
    simp only [map_sum, map_mul, σ.symm_apply_apply, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    have hterm : ∀ l : Fin n,
        (∑ j : Fin n, v l * (σ.symm (A l j) * B j i)) = if l = i then v l else 0 := fun l => by
      rw [← Finset.mul_sum, hAB l i]
      split_ifs <;> simp
    simp_rw [hterm]
    simp
  right_inv v := funext fun i => by
    simp only [map_sum, map_mul, σ.apply_symm_apply, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    have hterm : ∀ l : Fin n,
        (∑ j : Fin n, v l * (σ (B l j) * A j i)) = if l = i then v l else 0 := fun l => by
      rw [← Finset.mul_sum, hBA l i]
      split_ifs <;> simp
    simp_rw [hterm]
    simp

private noncomputable def tensorProdPerm {K : Type*} [Field K] {a b : ℕ}
    (σ : K ≃+* K) (g₁ : Perm (Fin a → K)) (g₂ : Perm (Fin b → K))
    (ha₁ : ∀ x y, g₁ (x + y) = g₁ x + g₁ y)
    (hs₁ : ∀ (c : K) x, g₁ (c • x) = σ c • g₁ x)
    (ha₂ : ∀ x y, g₂ (x + y) = g₂ x + g₂ y)
    (hs₂ : ∀ (c : K) x, g₂ (c • x) = σ c • g₂ x) :
    Perm (Fin (a * b) → K) :=
  let A_mat : Fin (a * b) → Fin (a * b) → K := fun p k =>
    g₁ (Pi.single (finProdFinEquiv.symm p).1 (1 : K) : Fin a → K) (finProdFinEquiv.symm k).1 *
    g₂ (Pi.single (finProdFinEquiv.symm p).2 (1 : K) : Fin b → K) (finProdFinEquiv.symm k).2
  let B_mat : Fin (a * b) → Fin (a * b) → K := fun p k =>
    g₁⁻¹ (Pi.single (finProdFinEquiv.symm p).1 (1 : K) : Fin a → K) (finProdFinEquiv.symm k).1 *
    g₂⁻¹ (Pi.single (finProdFinEquiv.symm p).2 (1 : K) : Fin b → K) (finProdFinEquiv.symm k).2
  have h1i : ∀ x y, g₁⁻¹ (x + y) = g₁⁻¹ x + g₁⁻¹ y := fun x y =>
    g₁.injective (by simp [ha₁])
  have hs1i : ∀ (c : K) x, g₁⁻¹ (c • x) = σ.symm c • g₁⁻¹ x := fun c x =>
    g₁.injective (by simp [hs₁])
  have h2i : ∀ x y, g₂⁻¹ (x + y) = g₂⁻¹ x + g₂⁻¹ y := fun x y =>
    g₂.injective (by simp [ha₂])
  have hs2i : ∀ (c : K) x, g₂⁻¹ (c • x) = σ.symm c • g₂⁻¹ x := fun c x =>
    g₂.injective (by simp [hs₂])
  have hexp₁ : ∀ (v : Fin a → K) i, g₁ v i = ∑ p : Fin a, σ (v p) * g₁ (Pi.single p (1 : K)) i := fun v i => by
    have hv : v = ∑ p : Fin a, v p • (Pi.single p (1 : K) : Fin a → K) := by
      ext p; simp [Finset.sum_apply, Pi.single_apply]
    nth_rw 1 [hv]
    have hsum : ∀ (S : Finset (Fin a)) (f : Fin a → Fin a → K), g₁ (∑ p ∈ S, f p) = ∑ p ∈ S, g₁ (f p) :=
      fun S f => by
        induction S using Finset.induction_on with
        | empty => exact perm_map_zero_of_add g₁ ha₁
        | @insert x S hx ih => simp [Finset.sum_insert hx, ha₁, ih]
    rw [hsum, Finset.sum_apply]
    simp only [hs₁, Pi.smul_apply, smul_eq_mul]
  have hexp₂ : ∀ (w : Fin b → K) j, g₂ w j = ∑ q : Fin b, σ (w q) * g₂ (Pi.single q (1 : K)) j := fun w j => by
    have hw : w = ∑ q : Fin b, w q • (Pi.single q (1 : K) : Fin b → K) := by
      ext q; simp [Finset.sum_apply, Pi.single_apply]
    nth_rw 1 [hw]
    have hsum : ∀ (S : Finset (Fin b)) (f : Fin b → Fin b → K), g₂ (∑ q ∈ S, f q) = ∑ q ∈ S, g₂ (f q) :=
      fun S f => by
        induction S using Finset.induction_on with
        | empty => exact perm_map_zero_of_add g₂ ha₂
        | @insert x S hx ih => simp [Finset.sum_insert hx, ha₂, ih]
    rw [hsum, Finset.sum_apply]
    simp only [hs₂, Pi.smul_apply, smul_eq_mul]
  have hexp₁i : ∀ (v : Fin a → K) i, g₁⁻¹ v i = ∑ p : Fin a, σ.symm (v p) * g₁⁻¹ (Pi.single p (1 : K)) i :=
    fun v i => by
      have hv : v = ∑ p : Fin a, v p • (Pi.single p (1 : K) : Fin a → K) := by
        ext p; simp [Finset.sum_apply, Pi.single_apply]
      nth_rw 1 [hv]
      have hsum : ∀ (S : Finset (Fin a)) (f : Fin a → Fin a → K), g₁⁻¹ (∑ p ∈ S, f p) = ∑ p ∈ S, g₁⁻¹ (f p) :=
        fun S f => by
          induction S using Finset.induction_on with
          | empty => exact perm_map_zero_of_add g₁⁻¹ h1i
          | @insert x S hx ih => simp [Finset.sum_insert hx, h1i, ih]
      rw [hsum, Finset.sum_apply]
      simp only [hs1i, Pi.smul_apply, smul_eq_mul]
  have hexp₂i : ∀ (w : Fin b → K) j, g₂⁻¹ w j = ∑ q : Fin b, σ.symm (w q) * g₂⁻¹ (Pi.single q (1 : K)) j :=
    fun w j => by
      have hw : w = ∑ q : Fin b, w q • (Pi.single q (1 : K) : Fin b → K) := by
        ext q; simp [Finset.sum_apply, Pi.single_apply]
      nth_rw 1 [hw]
      have hsum : ∀ (S : Finset (Fin b)) (f : Fin b → Fin b → K), g₂⁻¹ (∑ q ∈ S, f q) = ∑ q ∈ S, g₂⁻¹ (f q) :=
        fun S f => by
          induction S using Finset.induction_on with
          | empty => exact perm_map_zero_of_add g₂⁻¹ h2i
          | @insert x S hx ih => simp [Finset.sum_insert hx, h2i, ih]
      rw [hsum, Finset.sum_apply]
      simp only [hs2i, Pi.smul_apply, smul_eq_mul]
  semilinearMatrixPerm σ A_mat B_mat
    (fun l i => by
      rw [← finProdFinEquiv.sum_comp]
      have hf : ∑ x : Fin a × Fin b,
          σ.symm (A_mat l (finProdFinEquiv x)) * B_mat (finProdFinEquiv x) i =
          (∑ p : Fin a, σ.symm (g₁ (Pi.single (finProdFinEquiv.symm l).1 (1 : K)) p) *
              g₁⁻¹ (Pi.single p (1 : K)) (finProdFinEquiv.symm i).1) *
          (∑ q : Fin b, σ.symm (g₂ (Pi.single (finProdFinEquiv.symm l).2 (1 : K)) q) *
              g₂⁻¹ (Pi.single q (1 : K)) (finProdFinEquiv.symm i).2) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        dsimp only [A_mat, B_mat]
        rw [finProdFinEquiv.symm_apply_apply, map_mul]
        ring
      rw [hf, ← hexp₁i _ _, ← hexp₂i _ _]
      have hg1_inv : g₁⁻¹ (g₁ (Pi.single (finProdFinEquiv.symm l).1 (1 : K))) =
          Pi.single (finProdFinEquiv.symm l).1 (1 : K) := by
        rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
      have hg2_inv : g₂⁻¹ (g₂ (Pi.single (finProdFinEquiv.symm l).2 (1 : K))) =
          Pi.single (finProdFinEquiv.symm l).2 (1 : K) := by
        rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
      rw [hg1_inv, hg2_inv]
      by_cases hli : l = i
      · subst hli; simp [Pi.single_eq_same]
      · rw [if_neg hli]
        have hne : finProdFinEquiv.symm l ≠ finProdFinEquiv.symm i :=
          fun h => hli (finProdFinEquiv.symm.injective h)
        rcases ne_or_eq (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm i).1 with h1 | h1
        · rw [Pi.single_eq_of_ne h1.symm, zero_mul]
        · have h2 : (finProdFinEquiv.symm l).2 ≠ (finProdFinEquiv.symm i).2 := by
            intro h2; exact hne (Prod.ext h1 h2)
          rw [Pi.single_eq_of_ne h2.symm, mul_zero])
    (fun l i => by
      rw [← finProdFinEquiv.sum_comp]
      have hf : ∑ x : Fin a × Fin b,
          σ (B_mat l (finProdFinEquiv x)) * A_mat (finProdFinEquiv x) i =
          (∑ p : Fin a, σ (g₁⁻¹ (Pi.single (finProdFinEquiv.symm l).1 (1 : K)) p) *
              g₁ (Pi.single p (1 : K)) (finProdFinEquiv.symm i).1) *
          (∑ q : Fin b, σ (g₂⁻¹ (Pi.single (finProdFinEquiv.symm l).2 (1 : K)) q) *
              g₂ (Pi.single q (1 : K)) (finProdFinEquiv.symm i).2) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        dsimp only [A_mat, B_mat]
        rw [finProdFinEquiv.symm_apply_apply, map_mul]
        ring
      rw [hf, ← hexp₁ _ _, ← hexp₂ _ _]
      have hg1_inv : g₁ (g₁⁻¹ (Pi.single (finProdFinEquiv.symm l).1 (1 : K))) =
          Pi.single (finProdFinEquiv.symm l).1 (1 : K) := by
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
      have hg2_inv : g₂ (g₂⁻¹ (Pi.single (finProdFinEquiv.symm l).2 (1 : K))) =
          Pi.single (finProdFinEquiv.symm l).2 (1 : K) := by
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
      rw [hg1_inv, hg2_inv]
      by_cases hli : l = i
      · subst hli; simp [Pi.single_eq_same]
      · rw [if_neg hli]
        have hne : finProdFinEquiv.symm l ≠ finProdFinEquiv.symm i :=
          fun h => hli (finProdFinEquiv.symm.injective h)
        rcases ne_or_eq (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm i).1 with h1 | h1
        · rw [Pi.single_eq_of_ne h1.symm, zero_mul]
        · have h2 : (finProdFinEquiv.symm l).2 ≠ (finProdFinEquiv.symm i).2 := by
            intro h2; exact hne (Prod.ext h1 h2)
          rw [Pi.single_eq_of_ne h2.symm, mul_zero])

private noncomputable def tensorFinFun (R M : Type*) [Field R] [AddCommGroup M] [Module R M] (n : ℕ) :
    TensorProduct R M (Fin n → R) →ₗ[R] (Fin n → M) :=
  TensorProduct.lift
    { toFun := fun m =>
        { toFun := fun f j => f j • m
          map_add' := fun f g => funext fun j => by simp [add_smul]
          map_smul' := fun r f => funext fun j => by simp [mul_smul] }
      map_add' := fun m₁ m₂ => LinearMap.ext fun f => funext fun j => by simp [smul_add]
      map_smul' := fun r m => LinearMap.ext fun f => funext fun j => by
        simp [smul_comm (f j) r m] }

private lemma tensorFinFun_tmul (R M : Type*) [Field R] [AddCommGroup M] [Module R M] (n : ℕ)
    (m : M) (f : Fin n → R) (j : Fin n) : tensorFinFun R M n (m ⊗ₜ[R] f) j = f j • m := rfl

private noncomputable def tensorFinEquiv (R M : Type*) [Field R] [AddCommGroup M] [Module R M] (n : ℕ) :
    TensorProduct R M (Fin n → R) ≃ₗ[R] (Fin n → M) where
  toLinearMap := tensorFinFun R M n
  invFun := fun f => ∑ j : Fin n, f j ⊗ₜ[R] (Pi.single j (1 : R) : Fin n → R)
  left_inv := fun x => by
    induction x using TensorProduct.inductionOn with
    | tmul m w =>
      have hw_sum : w = ∑ j : Fin n, w j • (Pi.single j (1 : R) : Fin n → R) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      calc ∑ j : Fin n, (tensorFinFun R M n (m ⊗ₜ[R] w) j) ⊗ₜ[R] (Pi.single j (1 : R) : Fin n → R)
          = ∑ j : Fin n, (w j • m) ⊗ₜ[R] (Pi.single j (1 : R) : Fin n → R) := rfl
        _ = ∑ j : Fin n, m ⊗ₜ[R] (w j • (Pi.single j (1 : R) : Fin n → R)) :=
              Finset.sum_congr rfl fun j _ => TensorProduct.smul_tmul _ _ _
        _ = m ⊗ₜ[R] (∑ j : Fin n, w j • (Pi.single j (1 : R) : Fin n → R)) :=
              (TensorProduct.tmul_sum _ _ _).symm
        _ = m ⊗ₜ[R] w := by rw [← hw_sum]
    | add x y ihx ihy =>
      change ∑ j : Fin n, (tensorFinFun R M n (x + y) j) ⊗ₜ[R] (Pi.single j (1 : R) : Fin n → R) = x + y
      rw [map_add]
      simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) ihx ihy
  right_inv := fun f => by
    ext i
    change (tensorFinFun R M n (∑ j : Fin n, f j ⊗ₜ[R] (Pi.single j (1 : R) : Fin n → R))) i = f i
    rw [map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp [tensorFinFun_tmul]
    · intro j _ hji; simp [tensorFinFun_tmul, Pi.single_eq_of_ne (Ne.symm hji)]
    · intro hi; exact absurd (Finset.mem_univ i) hi

private noncomputable def finProdTensorFun (K : Type*) [Field K] (a b : ℕ) :
    TensorProduct K (Fin a → K) (Fin b → K) →ₗ[K] (Fin (a * b) → K) :=
  TensorProduct.lift
    { toFun := fun u =>
        { toFun := fun v k => u (finProdFinEquiv.symm k).1 * v (finProdFinEquiv.symm k).2
          map_add' := fun v₁ v₂ => funext fun k => by simp [mul_add]
          map_smul' := fun r v => funext fun k => by simp [mul_left_comm] }
      map_add' := fun u₁ u₂ => LinearMap.ext fun v => funext fun k => by simp [add_mul]
      map_smul' := fun r u => LinearMap.ext fun v => funext fun k => by simp [mul_assoc] }

private lemma finProdTensorFun_tmul (K : Type*) [Field K] (a b : ℕ)
    (u : Fin a → K) (v : Fin b → K) (k : Fin (a * b)) :
    finProdTensorFun K a b (u ⊗ₜ[K] v) k =
      u (finProdFinEquiv.symm k).1 * v (finProdFinEquiv.symm k).2 := rfl

private noncomputable def finProdTensorEquiv (K : Type*) [Field K] (a b : ℕ) :
    TensorProduct K (Fin a → K) (Fin b → K) ≃ₗ[K] (Fin (a * b) → K) where
  toLinearMap := finProdTensorFun K a b
  invFun := fun f => ∑ i : Fin a, (Pi.single i (1 : K) : Fin a → K) ⊗ₜ[K] fun j => f (finProdFinEquiv (i, j))
  left_inv := fun x => by
    induction x using TensorProduct.inductionOn with
    | tmul u v =>
      have hev : ∀ i j,
          finProdTensorFun K a b (u ⊗ₜ[K] v) (finProdFinEquiv (i, j)) = u i * v j := fun i j => by
        rw [finProdTensorFun_tmul, finProdFinEquiv.symm_apply_apply]
      have hv_eq : ∀ i, (fun j => u i * v j) = u i • v := fun i => funext fun j => rfl
      change ∑ i : Fin a, (Pi.single i (1 : K) : Fin a → K) ⊗ₜ[K]
          (fun j => finProdTensorFun K a b (u ⊗ₜ[K] v) (finProdFinEquiv (i, j))) = u ⊗ₜ[K] v
      simp_rw [hev, hv_eq, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
      have hu_sum : (∑ i : Fin a, u i • (Pi.single i (1 : K) : Fin a → K)) = u := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [hu_sum]
    | add x y ihx ihy =>
      change ∑ i : Fin a, (Pi.single i (1 : K) : Fin a → K) ⊗ₜ[K]
          (fun j => finProdTensorFun K a b (x + y) (finProdFinEquiv (i, j))) = x + y
      have hadd_f : ∀ i j, finProdTensorFun K a b (x + y) (finProdFinEquiv (i, j)) =
          finProdTensorFun K a b x (finProdFinEquiv (i, j)) +
          finProdTensorFun K a b y (finProdFinEquiv (i, j)) := fun i j => by
        rw [map_add, Pi.add_apply]
      simp_rw [hadd_f]
      change ∑ i : Fin a, (Pi.single i (1 : K) : Fin a → K) ⊗ₜ[K]
          ((fun j => finProdTensorFun K a b x (finProdFinEquiv (i, j))) +
           (fun j => finProdTensorFun K a b y (finProdFinEquiv (i, j)))) = x + y
      simp only [TensorProduct.tmul_add, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) ihx ihy
  right_inv := fun f => by
    ext k
    change (finProdTensorFun K a b (∑ i : Fin a, (Pi.single i (1 : K) : Fin a → K) ⊗ₜ[K]
        fun j => f (finProdFinEquiv (i, j)))) k = f k
    rw [map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single (finProdFinEquiv.symm k).1]
    · rw [finProdTensorFun_tmul, Pi.single_eq_same, one_mul, finProdFinEquiv.apply_symm_apply]
    · intro i _ hi
      rw [finProdTensorFun_tmul, Pi.single_eq_of_ne (Ne.symm hi), zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma subfield_mem_aut_invariant {p f f₀ : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hf₀ : 1 ≤ f₀)
    (K₀ : Subfield (GaloisField p f)) (hK₀_card : Nat.card K₀ = p ^ f₀)
    (σ : GaloisField p f ≃+* GaloisField p f) (x : GaloisField p f) (hx : x ∈ K₀) :
    σ x ∈ K₀ := by
  let K := GaloisField p f
  letI : Fintype K₀ := Fintype.ofFinite K₀
  have hK₀_fintype : Fintype.card K₀ = p ^ f₀ := by rw [← Nat.card_eq_fintype_card, hK₀_card]
  have hqpos : 1 < p ^ f₀ := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    calc 1 < 2 := by omega
      _ ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ f₀ := Nat.pow_le_pow_right (by omega) hf₀
  have hpow_sub : ∀ a : K₀, (a : K) ^ (p ^ f₀) = (a : K) := fun a => by
    by_cases ha0 : a = 0
    · subst ha0; simp [zero_pow (by omega : p ^ f₀ ≠ 0)]
    · letI : Fintype K₀ˣ := Fintype.ofFinite K₀ˣ
      let u : K₀ˣ := Units.mk0 a ha0
      have hu : u ^ Nat.card K₀ˣ = 1 := by
        rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
      have hUcard : Nat.card K₀ˣ = p ^ f₀ - 1 := by
        rw [Nat.card_units, hK₀_card]
      rw [hUcard] at hu
      have hu' : a ^ (p ^ f₀ - 1) = 1 := Units.ext_iff.1 hu
      have h1 : a ^ (p ^ f₀) = a := by
        calc a ^ (p ^ f₀) = a ^ ((p ^ f₀ - 1) + 1) := by
              rw [Nat.sub_add_cancel (le_of_lt hqpos)]
          _ = a ^ (p ^ f₀ - 1) * a := pow_succ a _
          _ = 1 * a := by rw [hu']
          _ = a := one_mul a
      exact congrArg Subtype.val h1
  let poly : Polynomial K := Polynomial.X ^ (p ^ f₀) - Polynomial.X
  have hpoly_ne : poly ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun q : Polynomial K => q.coeff 1) h0
    dsimp only [poly] at hcoeff
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_one,
      if_neg (by omega : 1 ≠ p ^ f₀), zero_sub, Polynomial.coeff_zero] at hcoeff
    exact one_ne_zero (neg_eq_zero.1 hcoeff)
  have hroots_card : poly.roots.card ≤ p ^ f₀ := by
    have h1 := Polynomial.card_roots' poly
    have hdeg : poly.natDegree ≤ p ^ f₀ := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · simp
      · simp [hqpos]
    exact h1.trans hdeg
  let S₀ : Finset K := (Finset.univ : Finset K₀).map ⟨Subtype.val, Subtype.coe_injective⟩
  have hS₀_card : S₀.card = p ^ f₀ := by
    rw [Finset.card_map, Finset.card_univ, hK₀_fintype]
  have hS₀_sub : S₀.val ≤ poly.roots := by
    rw [Finset.val_le_iff_val_subset]
    intro y hy
    simp only [S₀, Finset.mem_val, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
      true_and] at hy
    obtain ⟨a, rfl⟩ := hy
    rw [Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
    simp [poly, hpow_sub a]
  have hS₀_eq_roots : S₀.val = poly.roots :=
    Multiset.eq_of_le_of_card_le hS₀_sub (by change poly.roots.card ≤ S₀.card; omega)
  have hσ_root : σ x ∈ poly.roots := by
    rw [Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
    have hx_eq : x ^ (p ^ f₀) = x := hpow_sub ⟨x, hx⟩
    simp only [poly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    rw [← map_pow, hx_eq]
  rw [← hS₀_eq_roots] at hσ_root
  simp only [S₀, Finset.mem_val, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
    true_and] at hσ_root
  obtain ⟨a, ha⟩ := hσ_root
  exact ha ▸ a.2

private lemma c3_pos_lift {p m f d b_ext : ℕ} [Fact p.Prime] (hf : 1 ≤ f)
    (hb : 1 ≤ b_ext) (hmd : f * (d * b_ext) = m)
    [Nontrivial (Fin d → GaloisField p f)] [Nontrivial (Fin b_ext → GaloisField p f)]
    {G₀ : Subgroup (Perm (Fin m → ZMod p))}
    (ι : (Fin m → ZMod p) ≃+
      TensorProduct (GaloisField p f) (Fin d → GaloisField p f) (Fin b_ext → GaloisField p f))
    (ht : IsTensorSemilinear (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (πA : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p f) (Fin d → GaloisField p f))
    (πB : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p f) (Fin b_ext → GaloisField p f))
    (hcompat : ∀ (g : G₀.map (permCongrHom ι.toEquiv).toMonoidHom)
      (σ : GaloisField p f ≃+* GaloisField p f)
      (gA : Perm (Fin d → GaloisField p f)) (gB : Perm (Fin b_ext → GaloisField p f))
      (hgA : gA ∈ GammaL (GaloisField p f) (Fin d → GaloisField p f))
      (hgB : gB ∈ GammaL (GaloisField p f) (Fin b_ext → GaloisField p f)),
      (∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField p f] w) = (gA u) ⊗ₜ[GaloisField p f] (gB w)) →
      (πA g : Perm (ℙ (GaloisField p f) (Fin d → GaloisField p f))) = projPerm ⟨gA, hgA⟩ ∧
      (πB g : Perm (ℙ (GaloisField p f) (Fin b_ext → GaloisField p f))) = projPerm ⟨gB, hgB⟩)
    {K' : Type*} [Field K'] [Finite K'] [Algebra (GaloisField p f) K']
    [Module K' (Fin d → GaloisField p f)] [IsScalarTower (GaloisField p f) K' (Fin d → GaloisField p f)]
    (r d' : ℕ) (hr_pos : 0 < r) (hfr : Module.finrank (GaloisField p f) K' = r)
    (hd'_mul : r * d' = d) (hd'1 : 1 ≤ d')
    (hGA_le : (((πA.range.map (PGammaL _ _).subtype).comap
      (projHom (GaloisField p f) (Fin d → GaloisField p f))).map (GammaL _ _).subtype) ≤
      GammaL K' (Fin d → GaloisField p f)) :
    ∃ ( _ : Nontrivial (Fin d' → GaloisField p (f * r)))
      ( _ : Nontrivial (Fin b_ext → GaloisField p (f * r)))
      (ι' : (Fin m → ZMod p) ≃+
        TensorProduct (GaloisField p (f * r)) (Fin d' → GaloisField p (f * r))
          (Fin b_ext → GaloisField p (f * r))),
      IsTensorSemilinear (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) := by
  classical
  let K := GaloisField p f
  let A := Fin d → K
  let B := Fin b_ext → K
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype K' := Fintype.ofFinite K'
  let H_A := πA.range.map (PGammaL K A).subtype
  let G_A := (H_A.comap (projHom K A)).map (GammaL K A).subtype
  have hK'card : Fintype.card K' = p ^ (f * r) := by
    have h1 : Fintype.card K' = (Fintype.card K) ^ r := by
      have hbK' := Module.natCard_eq_pow_finrank (K := K) (V := K')
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hfr] at hbK'
      exact hbK'
    have hKcard : Fintype.card K = p ^ f := by
      rw [Fintype.card_eq_nat_card, GaloisField.card p f (by omega)]
    rw [h1, hKcard, ← pow_mul]
  let K_n := GaloisField p (f * r)
  let _ : Fintype K_n := Fintype.ofFinite K_n
  let A_n := Fin d' → K_n
  let B_n := Fin b_ext → K_n
  have hK_n_card : Fintype.card K_n = p ^ (f * r) := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p (f * r) (by nlinarith)]
  let eK' : K' ≃+* K_n := FiniteField.ringEquivOfCardEq (by rw [hK'card, hK_n_card])
  have hd'_dim : Module.finrank K' A = d' := by
    have h1 := Module.finrank_mul_finrank K K' A
    rw [hfr, Module.finrank_fin_fun] at h1
    exact Nat.mul_left_cancel hr_pos (h1.trans hd'_mul.symm)
  let bA' : Module.Basis (Fin d') K' A := Module.finBasisOfFinrankEq K' A hd'_dim
  let eA : A ≃+ A_n :=
    bA'.equivFun.toAddEquiv.trans (AddEquiv.piCongrRight fun _ => eK'.toAddEquiv)
  have heA_smul : ∀ (r' : K') (u : A), eA (r' • u) = eK' r' • eA u := fun r' u => by
    ext i
    change eK' (bA'.equivFun (r' • u) i) = eK' r' * eK' (bA'.equivFun u i)
    rw [bA'.equivFun.map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
  have heA_K : ∀ (c : K) (u : A), eA (c • u) = eK' (algebraMap K K' c) • eA u := fun c u => by
    rw [← algebraMap_smul K' c u]
    exact heA_smul _ _
  let instA : Nontrivial A_n := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, hd'1⟩)⟩⟩
  let instB : Nontrivial B_n := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, hb⟩)⟩⟩
  let ι_mid : TensorProduct K A B ≃+ TensorProduct K_n A_n B_n :=
    (tensorFinEquiv K A b_ext).toAddEquiv.trans
      ((AddEquiv.piCongrRight fun _ => eA).trans (tensorFinEquiv K_n A_n b_ext).symm.toAddEquiv)
  let ι' : (Fin m → ZMod p) ≃+ TensorProduct K_n A_n B_n := ι.trans ι_mid
  have h_mid_tmul : ∀ (u : A) (w : B),
      ι_mid (u ⊗ₜ[K] w) = (eA u) ⊗ₜ[K_n] (fun j => eK' (algebraMap K K' (w j))) := by
    intro u w
    change (tensorFinEquiv K_n A_n b_ext).symm (fun j => eA (w j • u)) = _
    have hfun : (fun j => eA (w j • u)) =
        (tensorFinEquiv K_n A_n b_ext) ((eA u) ⊗ₜ[K_n] (fun j => eK' (algebraMap K K' (w j)))) := by
      ext j
      rw [heA_K (w j) u]
      rfl
    rw [hfun]
    exact (tensorFinEquiv K_n A_n b_ext).symm_apply_apply _
  refine ⟨instA, instB, ι', isTensorSemilinear_of_add_split ?_ ?_⟩
  · rintro _ ⟨g₀, hg₀, rfl⟩ x y
    let g_ext : G₀.map (permCongrHom ι.toEquiv).toMonoidHom :=
      ⟨permCongrHom ι.toEquiv g₀, Subgroup.mem_map.2 ⟨g₀, hg₀, rfl⟩⟩
    obtain ⟨_, hadd, _⟩ := ht.le_gammaL g_ext.2
    change ι_mid (g_ext.1 (ι_mid.symm (x + y))) = _
    rw [ι_mid.symm.map_add, hadd, ι_mid.map_add]; rfl
  · intro g' hg'
    obtain ⟨g₀, hg₀, rfl⟩ := Subgroup.mem_map.1 hg'
    let g_ext : G₀.map (permCongrHom ι.toEquiv).toMonoidHom :=
      ⟨permCongrHom ι.toEquiv g₀, Subgroup.mem_map.2 ⟨g₀, hg₀, rfl⟩⟩
    obtain ⟨σ, gA, gB, haA, hsA, haB, hsB, heq_ext⟩ := ht.split g_ext.1 g_ext.2
    have hgA_gam : gA ∈ GammaL K A := ⟨σ, haA, hsA⟩
    have hgB_gam : gB ∈ GammaL K B := ⟨σ, haB, hsB⟩
    have hgA_GA : gA ∈ G_A := by
      have hproj : (πA g_ext : Perm (ℙ K A)) = projPerm ⟨gA, hgA_gam⟩ :=
        (hcompat g_ext σ gA gB hgA_gam hgB_gam heq_ext).1
      exact Subgroup.mem_map.2 ⟨⟨gA, hgA_gam⟩, Subgroup.mem_map.2
        ⟨πA g_ext, MonoidHom.mem_range.2 ⟨g_ext, rfl⟩, hproj⟩, rfl⟩
    obtain ⟨σ', haA', hsA'⟩ := hGA_le hgA_GA
    have hσ_agree : ∀ c : K, σ' (algebraMap K K' c) = algebraMap K K' (σ c) := by
      intro c
      obtain ⟨u₀, hu₀⟩ := exists_ne (0 : A)
      have hgu₀ : gA u₀ ≠ 0 := fun h0 =>
        hu₀ (gA.injective (h0.trans (perm_map_zero_of_add gA haA).symm))
      have h1 : gA (algebraMap K K' c • u₀) = σ' (algebraMap K K' c) • gA u₀ := hsA' _ u₀
      have h2 : gA (algebraMap K K' c • u₀) = algebraMap K K' (σ c) • gA u₀ := by
        rw [algebraMap_smul, hsA, algebraMap_smul]
      have hsub : (σ' (algebraMap K K' c) - algebraMap K K' (σ c)) • gA u₀ = 0 := by
        rw [sub_smul, ← h1, h2, sub_self]
      rcases smul_eq_zero.1 hsub with hz | hz
      · exact sub_eq_zero.1 hz
      · exact absurd hz hgu₀
    let σ_n : K_n ≃+* K_n := (eK'.symm.trans σ').trans eK'
    have hσn_agree : ∀ c : K, σ_n (eK' (algebraMap K K' c)) = eK' (algebraMap K K' (σ c)) := fun c => by
      change eK' (σ' (eK'.symm (eK' (algebraMap K K' c)))) = _
      rw [eK'.symm_apply_apply, hσ_agree]
    let gA_n : Perm A_n := (permCongrHom eA.toEquiv) gA
    have hgA_n_add : ∀ x y : A_n, gA_n (x + y) = gA_n x + gA_n y := fun x y => by
      change eA (gA (eA.symm (x + y))) = eA (gA (eA.symm x)) + eA (gA (eA.symm y))
      rw [eA.symm.map_add, haA', eA.map_add]
    have hgA_n_smul : ∀ (c : K_n) (x : A_n), gA_n (c • x) = σ_n c • gA_n x := fun c x => by
      change eA (gA (eA.symm (c • x))) = σ_n c • eA (gA (eA.symm x))
      have he_sm : eA.symm (c • x) = eK'.symm c • eA.symm x := by
        apply eA.injective
        rw [eA.apply_symm_apply, heA_smul, eK'.apply_symm_apply, eA.apply_symm_apply]
      rw [he_sm, hsA', heA_smul]
      rfl
    have hgi : ∀ z : B, gB (gB⁻¹ z) = z := fun z => by
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
    have hgi' : ∀ z : B, gB⁻¹ (gB z) = z := fun z => by
      rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
    have hgB_inv_add : ∀ x y : B, gB⁻¹ (x + y) = gB⁻¹ x + gB⁻¹ y := fun x y =>
      gB.injective (by rw [haB, hgi, hgi, hgi])
    have hgB_inv_smul : ∀ (c : K) (x : B), gB⁻¹ (c • x) = σ.symm c • gB⁻¹ x := fun c x =>
      gB.injective (by rw [hsB, hgi, hgi, σ.apply_symm_apply])
    have hσn_inv_agree : ∀ c : K, σ_n.symm (eK' (algebraMap K K' c)) =
        eK' (algebraMap K K' (σ.symm c)) := fun c => by
      apply σ_n.injective
      rw [σ_n.apply_symm_apply, hσn_agree, σ.apply_symm_apply]
    have hB_exp : ∀ (w : B) (i : Fin b_ext), gB w i =
        ∑ j : Fin b_ext, σ (w j) * gB (Pi.single j (1 : K) : B) i := by
      intro w i
      have hw_sum : w = ∑ j : Fin b_ext, w j • (Pi.single j (1 : K) : B) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      nth_rw 1 [hw_sum]
      have hgB_lin_sum : ∀ (S : Finset (Fin b_ext)) (c : Fin b_ext → B),
          gB (∑ j ∈ S, c j) = ∑ j ∈ S, gB (c j) := fun S c => by
        induction S using Finset.induction_on with
        | empty => exact perm_map_zero_of_add gB haB
        | @insert a S ha ih => simp [Finset.sum_insert ha, haB, ih]
      rw [hgB_lin_sum]
      simp only [Finset.sum_apply, hsB, Pi.smul_apply, smul_eq_mul]
    have hBi_exp : ∀ (w : B) (i : Fin b_ext), gB⁻¹ w i =
        ∑ j : Fin b_ext, σ.symm (w j) * gB⁻¹ (Pi.single j (1 : K) : B) i := by
      intro w i
      have hw_sum : w = ∑ j : Fin b_ext, w j • (Pi.single j (1 : K) : B) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      nth_rw 1 [hw_sum]
      have hgi_sum : ∀ (S : Finset (Fin b_ext)) (c : Fin b_ext → B),
          gB⁻¹ (∑ j ∈ S, c j) = ∑ j ∈ S, gB⁻¹ (c j) := fun S c => by
        induction S using Finset.induction_on with
        | empty => exact perm_map_zero_of_add gB⁻¹ hgB_inv_add
        | @insert a S ha ih => simp [Finset.sum_insert ha, hgB_inv_add, ih]
      rw [hgi_sum]
      simp only [Finset.sum_apply, hgB_inv_smul, Pi.smul_apply, smul_eq_mul]
    have hB_single_inv : ∀ (l k : Fin b_ext),
        ∑ j : Fin b_ext, σ.symm (gB (Pi.single l (1 : K) : B) j) *
            gB⁻¹ (Pi.single j (1 : K) : B) k =
          (Pi.single l (1 : K) : B) k := fun l k => by
      rw [← hBi_exp (gB (Pi.single l (1 : K) : B)) k, hgi']
    have hB_single_fwd : ∀ (l k : Fin b_ext),
        ∑ j : Fin b_ext, σ (gB⁻¹ (Pi.single l (1 : K) : B) j) *
            gB (Pi.single j (1 : K) : B) k =
          (Pi.single l (1 : K) : B) k := fun l k => by
      rw [← hB_exp (gB⁻¹ (Pi.single l (1 : K) : B)) k, hgi]
    let A_mat : Fin b_ext → Fin b_ext → K_n := fun j i =>
      eK' (algebraMap K K' (gB (Pi.single j (1 : K) : B) i))
    let B_mat : Fin b_ext → Fin b_ext → K_n := fun j i =>
      eK' (algebraMap K K' (gB⁻¹ (Pi.single j (1 : K) : B) i))
    have hAB_mat : ∀ l i, ∑ j : Fin b_ext, σ_n.symm (A_mat l j) * B_mat j i = if l = i then 1 else 0 := by
      intro l i
      simp only [A_mat, B_mat, hσn_inv_agree, ← map_mul, ← map_sum]
      rw [hB_single_inv l i]
      simp [Pi.single_apply, eq_comm]
    have hBA_mat : ∀ l i, ∑ j : Fin b_ext, σ_n (B_mat l j) * A_mat j i = if l = i then 1 else 0 := by
      intro l i
      simp only [A_mat, B_mat, hσn_agree, ← map_mul, ← map_sum]
      rw [hB_single_fwd l i]
      simp [Pi.single_apply, eq_comm]
    let gB_n : Perm B_n := semilinearMatrixPerm σ_n A_mat B_mat hAB_mat hBA_mat
    have hgB_n_add : ∀ x y : B_n, gB_n (x + y) = gB_n x + gB_n y := fun x y => funext fun i => by
      change ∑ j : Fin b_ext, σ_n (x j + y j) * A_mat j i = _
      simp only [map_add, add_mul, Finset.sum_add_distrib]
      rfl
    have hgB_n_smul : ∀ (c : K_n) (x : B_n), gB_n (c • x) = σ_n c • gB_n x := fun c x => funext fun i => by
      change ∑ j : Fin b_ext, σ_n (c * x j) * A_mat j i = σ_n c * ∑ j : Fin b_ext, σ_n (x j) * A_mat j i
      simp only [map_mul, mul_assoc, Finset.mul_sum]
    refine ⟨σ_n, gA_n, gB_n, hgA_n_add, hgA_n_smul, hgB_n_add, hgB_n_smul, fun u' w' => ?_⟩
    have hw'_sum : w' = ∑ j : Fin b_ext, w' j • (Pi.single j (1 : K_n) : B_n) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    nth_rw 1 [hw'_sum]
    rw [TensorProduct.tmul_sum]
    have hadd_g' : ∀ x y : TensorProduct K_n A_n B_n,
        (permCongrHom ι'.toEquiv g₀) (x + y) =
          (permCongrHom ι'.toEquiv g₀) x + (permCongrHom ι'.toEquiv g₀) y := fun x y => by
      obtain ⟨_, hadd, _⟩ := ht.le_gammaL g_ext.2
      change ι_mid (g_ext.1 (ι_mid.symm (x + y))) = _
      rw [ι_mid.symm.map_add, hadd, ι_mid.map_add]; rfl
    have hlin_sum : ∀ (S : Finset (Fin b_ext)) (f : Fin b_ext → TensorProduct K_n A_n B_n),
        (permCongrHom ι'.toEquiv g₀) (∑ j ∈ S, f j) =
          ∑ j ∈ S, (permCongrHom ι'.toEquiv g₀) (f j) := fun S f => by
      induction S using Finset.induction_on with
      | empty => simpa using perm_map_zero_of_add (permCongrHom ι'.toEquiv g₀) hadd_g'
      | @insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd_g', ih]
    change (permCongrHom ι'.toEquiv g₀) _ = _
    rw [hlin_sum]
    have hterm_eq : ∀ j : Fin b_ext,
        (permCongrHom ι'.toEquiv g₀) (u' ⊗ₜ[K_n] (w' j • (Pi.single j (1 : K_n) : B_n))) =
          (gA_n u') ⊗ₜ[K_n] (σ_n (w' j) • gB_n (Pi.single j (1 : K_n) : B_n)) := fun j => by
      rw [← TensorProduct.smul_tmul]
      have hu_pre := eA.apply_symm_apply (w' j • u')
      have hsing_pre : (fun i => eK' (algebraMap K K' ((Pi.single j (1 : K) : B) i))) =
          (Pi.single j (1 : K_n) : B_n) := by
        ext i; simp [Pi.single_apply, apply_ite]
      have hmid_pre : ι_mid ((eA.symm (w' j • u')) ⊗ₜ[K] (Pi.single j (1 : K) : B)) =
          (w' j • u') ⊗ₜ[K_n] (Pi.single j (1 : K_n) : B_n) := by
        rw [h_mid_tmul, hu_pre, hsing_pre]
      have hstep1 : (permCongrHom ι'.toEquiv g₀) ((w' j • u') ⊗ₜ[K_n] (Pi.single j (1 : K_n) : B_n)) =
          ι_mid (g_ext.1 ((eA.symm (w' j • u')) ⊗ₜ[K] (Pi.single j (1 : K) : B))) := by
        change ι_mid (ι (g₀ (ι.symm (ι_mid.symm ((w' j • u') ⊗ₜ[K_n] (Pi.single j (1 : K_n) : B_n)))))) = _
        rw [← hmid_pre, ι_mid.symm_apply_apply]
        rfl
      rw [hstep1, heq_ext, h_mid_tmul]
      have hgA_eq : eA (gA (eA.symm (w' j • u'))) = σ_n (w' j) • gA_n u' := by
        change gA_n (w' j • u') = σ_n (w' j) • gA_n u'
        exact hgA_n_smul (w' j) u'
      have hgB_eq : (fun i => eK' (algebraMap K K' (gB (Pi.single j (1 : K) : B) i))) =
          gB_n (Pi.single j (1 : K_n) : B_n) := by
        ext i
        change A_mat j i = ∑ l : Fin b_ext, σ_n ((Pi.single j (1 : K_n) : B_n) l) * A_mat l i
        rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hlj; simp [Pi.single_eq_of_ne hlj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hgA_eq, hgB_eq, TensorProduct.smul_tmul]
    rw [Finset.sum_congr rfl fun j _ => hterm_eq j, ← TensorProduct.tmul_sum]
    congr 1
    ext i
    change (∑ j : Fin b_ext, σ_n (w' j) • gB_n (Pi.single j (1 : K_n) : B_n)) i =
      ∑ j : Fin b_ext, σ_n (w' j) * A_mat j i
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    change σ_n (w' j) * (∑ l : Fin b_ext, σ_n ((Pi.single j (1 : K_n) : B_n) l) * A_mat l i) =
      σ_n (w' j) * A_mat j i
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj; simp [Pi.single_eq_of_ne hlj]
    · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma c3_fha_step {p m f d b_ext : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd8 : 8 ≤ d)
    (hb : 1 ≤ b_ext) (hbd : b_ext ≤ d) (hmd : f * (d * b_ext) = m)
    [Nontrivial (Fin d → GaloisField p f)] [Nontrivial (Fin b_ext → GaloisField p f)]
    {G₀ : Subgroup (Perm (Fin m → ZMod p))}
    (ι : (Fin m → ZMod p) ≃+
      TensorProduct (GaloisField p f) (Fin d → GaloisField p f) (Fin b_ext → GaloisField p f))
    (ht : IsTensorSemilinear (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (πA : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p f) (Fin d → GaloisField p f))
    (πB : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p f) (Fin b_ext → GaloisField p f))
    (hcompat : ∀ (g : G₀.map (permCongrHom ι.toEquiv).toMonoidHom)
      (σ : GaloisField p f ≃+* GaloisField p f)
      (gA : Perm (Fin d → GaloisField p f)) (gB : Perm (Fin b_ext → GaloisField p f))
      (hgA : gA ∈ GammaL (GaloisField p f) (Fin d → GaloisField p f))
      (hgB : gB ∈ GammaL (GaloisField p f) (Fin b_ext → GaloisField p f)),
      (∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField p f] w) = (gA u) ⊗ₜ[GaloisField p f] (gB w)) →
      (πA g : Perm (ℙ (GaloisField p f) (Fin d → GaloisField p f))) = projPerm ⟨gA, hgA⟩ ∧
      (πB g : Perm (ℙ (GaloisField p f) (Fin b_ext → GaloisField p f))) = projPerm ⟨gB, hgB⟩)
    (hBig : (p ^ f) ^ (8 * d * b_ext) < Nat.card (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (hC3 : IsAschbacherC3GL (K := GaloisField p f)
      (((πA.range.map (PGammaL _ _).subtype).comap
        (projHom (GaloisField p f) (Fin d → GaloisField p f))).map (GammaL _ _).subtype))
    (ih_d : ∀ d' < d, 1 ≤ d' → ∀ f' b' : ℕ, 1 ≤ f' → 1 ≤ b' → b' ≤ d' →
      f' * (d' * b') = m →
      ∀ [Nontrivial (Fin d' → GaloisField p f')] [Nontrivial (Fin b' → GaloisField p f')]
        (ι' : (Fin m → ZMod p) ≃+
          TensorProduct (GaloisField p f') (Fin d' → GaloisField p f') (Fin b' → GaloisField p f')),
        IsTensorSemilinear (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) →
        (p ^ f') ^ (8 * d' * b') < Nat.card (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) →
        IsLinearlyImprimitive (K := ZMod p) G₀ ∨ IsInF3 G₀) :
    IsLinearlyImprimitive (K := ZMod p) G₀ ∨ IsInF3 G₀ := by
  classical
  let K := GaloisField p f
  let A := Fin d → K
  let B := Fin b_ext → K
  let _ : Fintype K := Fintype.ofFinite K
  let H_A := πA.range.map (PGammaL K A).subtype
  let G_A := (H_A.comap (projHom K A)).map (GammaL K A).subtype
  obtain ⟨K', hF', hFin', hAlg', hMod', hST', r, hr_prime, hfr, hGA_le⟩ := hC3
  let _ := hF'
  let _ := hFin'
  let _ := hAlg'
  let _ := hMod'
  let _ := hST'
  let d' := Module.finrank K' A
  have hd'_mul : r * d' = d := by
    have h1 := Module.finrank_mul_finrank K K' A
    rw [hfr, Module.finrank_fin_fun] at h1
    exact h1
  have hr2 : 2 ≤ r := hr_prime.two_le
  have hd'1 : 1 ≤ d' := by
    by_contra h0
    have hz : d' = 0 := by omega
    rw [hz, mul_zero] at hd'_mul
    omega
  have hd'_lt : d' < d := by
    have : 2 * d' ≤ r * d' := Nat.mul_le_mul_right d' hr2
    omega
  let _ : Fintype K' := Fintype.ofFinite K'
  have hK'card : Fintype.card K' = p ^ (f * r) := by
    have h1 : Fintype.card K' = (Fintype.card K) ^ r := by
      have hbK' := Module.natCard_eq_pow_finrank (K := K) (V := K')
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hfr] at hbK'
      exact hbK'
    have hKcard : Fintype.card K = p ^ f := by
      rw [Fintype.card_eq_nat_card, GaloisField.card p f (by omega)]
    rw [h1, hKcard, ← pow_mul]
  let K_n := GaloisField p (f * r)
  let _ : Fintype K_n := Fintype.ofFinite K_n
  let A_n := Fin d' → K_n
  let B_n := Fin b_ext → K_n
  have hK_n_card : Fintype.card K_n = p ^ (f * r) := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p (f * r) (by nlinarith)]
  let eK' : K' ≃+* K_n := FiniteField.ringEquivOfCardEq (by rw [hK'card, hK_n_card])
  have hd'_dim : Module.finrank K' A = d' := rfl
  let bA' : Module.Basis (Fin d') K' A := Module.finBasisOfFinrankEq K' A hd'_dim
  let eA : A ≃+ A_n :=
    bA'.equivFun.toAddEquiv.trans (AddEquiv.piCongrRight fun _ => eK'.toAddEquiv)
  have heA_smul : ∀ (r' : K') (u : A), eA (r' • u) = eK' r' • eA u := fun r' u => by
    ext i
    change eK' (bA'.equivFun (r' • u) i) = eK' r' * eK' (bA'.equivFun u i)
    rw [bA'.equivFun.map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
  by_cases hbd' : b_ext ≤ d'
  · obtain ⟨instA, instB, ι', ht'⟩ := c3_pos_lift hf hb hmd ι ht πA πB hcompat r d'
      hr_prime.pos hfr hd'_mul hd'1 hGA_le
    let _ := instA
    let _ := instB
    have hBig' : (p ^ (f * r)) ^ (8 * d' * b_ext) < Nat.card (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) := by
      have hcard_eq : Nat.card (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) =
          Nat.card (G₀.map (permCongrHom ι.toEquiv).toMonoidHom) := by
        rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ (permCongrHom ι'.toEquiv).injective).symm.toEquiv,
          Nat.card_congr (Subgroup.equivMapOfInjective _ _ (permCongrHom ι.toEquiv).injective).symm.toEquiv]
      have hpow_eq : (p ^ (f * r)) ^ (8 * d' * b_ext) = (p ^ f) ^ (8 * d * b_ext) := by
        rw [← pow_mul, ← pow_mul]
        congr 1
        calc f * r * (8 * d' * b_ext) = f * (8 * (r * d') * b_ext) := by ring
          _ = f * (8 * d * b_ext) := by rw [hd'_mul]
      rw [hcard_eq, hpow_eq]
      exact hBig
    have hmd' : f * r * (d' * b_ext) = m := by
      calc f * r * (d' * b_ext) = f * ((r * d') * b_ext) := by ring
        _ = f * (d * b_ext) := by rw [hd'_mul]
        _ = m := hmd
    exact ih_d d' hd'_lt hd'1 (f * r) b_ext (by nlinarith) hb hbd' hmd' ι' ht' hBig'
  · have hGA_lt : Nat.card G_A < (p ^ (f * r)) ^ (d' * d' + 1) := by
      let eGam : GammaL K' A ≃* GammaL K_n A_n :=
        { toFun := fun g => ⟨(permCongrHom eA.toEquiv) g.1, by
            obtain ⟨σ', ha', hs'⟩ := g.2
            refine ⟨(eK'.symm.trans σ').trans eK', ?_, ?_⟩
            · intro x y
              change eA (g.1 (eA.symm (x + y))) = eA (g.1 (eA.symm x)) + eA (g.1 (eA.symm y))
              rw [eA.symm.map_add, ha', eA.map_add]
            · intro c x
              have he_sm : eA.symm (c • x) = eK'.symm c • eA.symm x := by
                apply eA.injective; rw [eA.apply_symm_apply, heA_smul, eK'.apply_symm_apply,
                  eA.apply_symm_apply]
              change eA (g.1 (eA.symm (c • x))) = _
              rw [he_sm, hs', heA_smul]
              rfl⟩
          invFun := fun g => ⟨(permCongrHom eA.symm.toEquiv) g.1, by
            obtain ⟨σn, han, hsn⟩ := g.2
            refine ⟨(eK'.trans σn).trans eK'.symm, ?_, ?_⟩
            · intro x y
              change eA.symm (g.1 (eA (x + y))) = eA.symm (g.1 (eA x)) + eA.symm (g.1 (eA y))
              rw [eA.map_add, han, eA.symm.map_add]
            · intro c x
              apply eA.injective
              change eA (eA.symm (g.1 (eA (c • x)))) =
                eA (((eK'.trans σn).trans eK'.symm) c • eA.symm (g.1 (eA x)))
              rw [eA.apply_symm_apply, heA_smul, hsn, heA_smul, eA.apply_symm_apply]
              simp [RingEquiv.trans_apply]⟩
          left_inv := fun g => Subtype.ext (by ext x; simp [permCongrHom])
          right_inv := fun g => Subtype.ext (by ext x; simp [permCongrHom])
          map_mul' := fun g₁ g₂ => Subtype.ext (map_mul _ g₁.1 g₂.1) }
      have hcard_GA : Nat.card G_A ≤ Nat.card (GammaL K_n A_n) := by
        calc Nat.card G_A ≤ Nat.card (GammaL K' A) :=
              Nat.card_le_card_of_injective (fun g => ⟨g.1, hGA_le g.2⟩)
                (fun a b h => Subtype.ext (congrArg (fun z : GammaL K' A => (z : Perm A)) h))
          _ = Nat.card (GammaL K_n A_n) := Nat.card_congr eGam.toEquiv
      exact lt_of_le_of_lt hcard_GA (card_GammaL_lt_pow_succ (p := p) (f := f * r) (d := d')
        (by nlinarith) hd'1)
    have hcard_ext : Nat.card (G₀.map (permCongrHom ι.toEquiv).toMonoidHom) ≤
        Nat.card G_A * Nat.card (PGammaL K B) :=
      isTensor_card_le (K := K) (A := A) (B := B) (by rw [Module.finrank_fin_fun]; omega)
        ht πA πB hcompat
    have hb2 : 2 ≤ b_ext := by omega
    have hPG_lt : Nat.card (PGammaL K B) < (p ^ f) ^ (b_ext * b_ext) :=
      card_PGammaL_lt_pow (p := p) (f := f) (d := b_ext) hf hb2
    have hqpos : 0 < p ^ f := pow_pos (Fact.out : p.Prime).pos f
    have hbound : Nat.card (G₀.map (permCongrHom ι.toEquiv).toMonoidHom) < (p ^ f) ^ (8 * d * b_ext) := by
      have hexp : r * (d' * d' + 1) + b_ext * b_ext ≤ 8 * d * b_ext := by
        have h1 : d' * d' ≤ d' * b_ext := Nat.mul_le_mul_left d' (by omega)
        have h2 : r * (d' * d') ≤ r * (d' * b_ext) := Nat.mul_le_mul_left r h1
        have h3 : r * (d' * b_ext) = d * b_ext := by rw [← hd'_mul]; ring
        have h4 : r ≤ d := by
          have := Nat.mul_le_mul_left r hd'1
          omega
        have h5 : b_ext * b_ext ≤ d * b_ext := Nat.mul_le_mul_right b_ext hbd
        have h6 : r ≤ d * b_ext := h4.trans (Nat.le_mul_of_pos_right d hb)
        calc r * (d' * d' + 1) + b_ext * b_ext
            = r * (d' * d') + r + b_ext * b_ext := by ring
          _ ≤ d * b_ext + d * b_ext + d * b_ext :=
              Nat.add_le_add (Nat.add_le_add (h2.trans_eq h3) h6) h5
          _ = 3 * (d * b_ext) := by ring
          _ ≤ 8 * d * b_ext :=
              (Nat.mul_le_mul_right (d * b_ext) (by omega : 3 ≤ 8)).trans_eq (by ring)
      calc Nat.card (G₀.map (permCongrHom ι.toEquiv).toMonoidHom)
          ≤ Nat.card G_A * Nat.card (PGammaL K B) := hcard_ext
        _ < (p ^ (f * r)) ^ (d' * d' + 1) * (p ^ f) ^ (b_ext * b_ext) := by
            have h1 : Nat.card G_A * Nat.card (PGammaL K B) <
                (p ^ (f * r)) ^ (d' * d' + 1) * Nat.card (PGammaL K B) :=
              Nat.mul_lt_mul_of_pos_right hGA_lt (Nat.card_pos : 0 < Nat.card (PGammaL K B))
            have h2 : (p ^ (f * r)) ^ (d' * d' + 1) * Nat.card (PGammaL K B) <
                (p ^ (f * r)) ^ (d' * d' + 1) * (p ^ f) ^ (b_ext * b_ext) :=
              Nat.mul_lt_mul_of_pos_left hPG_lt (pow_pos (pow_pos (Fact.out : p.Prime).pos (f * r)) (d' * d' + 1))
            exact h1.trans h2
        _ = (p ^ f) ^ (r * (d' * d' + 1) + b_ext * b_ext) := by
            have hpow_fr : p ^ (f * r) = (p ^ f) ^ r := by rw [pow_mul]
            rw [hpow_fr, ← pow_mul, ← pow_add]
        _ ≤ (p ^ f) ^ (8 * d * b_ext) := Nat.pow_le_pow_right hqpos hexp
    exact absurd hBig (not_lt_of_gt hbound)

private lemma c4_pos_lift {p m f d b_ext : ℕ} [Fact p.Prime] (hf : 1 ≤ f)
    (hb : 1 ≤ b_ext) [Nontrivial (Fin d → GaloisField p f)]
    [Nontrivial (Fin b_ext → GaloisField p f)]
    {G₀ : Subgroup (Perm (Fin m → ZMod p))}
    (ι : (Fin m → ZMod p) ≃+
      TensorProduct (GaloisField p f) (Fin d → GaloisField p f) (Fin b_ext → GaloisField p f))
    (ht : IsTensorSemilinear (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (πA : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p f) (Fin d → GaloisField p f))
    (πB : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p f) (Fin b_ext → GaloisField p f))
    (hcompat : ∀ (g : G₀.map (permCongrHom ι.toEquiv).toMonoidHom)
      (σ : GaloisField p f ≃+* GaloisField p f)
      (gA : Perm (Fin d → GaloisField p f)) (gB : Perm (Fin b_ext → GaloisField p f))
      (hgA : gA ∈ GammaL (GaloisField p f) (Fin d → GaloisField p f))
      (hgB : gB ∈ GammaL (GaloisField p f) (Fin b_ext → GaloisField p f)),
      (∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField p f] w) = (gA u) ⊗ₜ[GaloisField p f] (gB w)) →
      (πA g : Perm (ℙ (GaloisField p f) (Fin d → GaloisField p f))) = projPerm ⟨gA, hgA⟩ ∧
      (πB g : Perm (ℙ (GaloisField p f) (Fin b_ext → GaloisField p f))) = projPerm ⟨gB, hgB⟩)
    (a₁ b₁ : ℕ) (ha1_pos : 1 ≤ a₁) (hb1_pos : 1 ≤ b₁)
    (eA : (Fin d → GaloisField p f) ≃ₗ[GaloisField p f]
      TensorProduct (GaloisField p f) (Fin a₁ → GaloisField p f) (Fin b₁ → GaloisField p f))
    (hsplit1 : ∀ g ∈ (((πA.range.map (PGammaL _ _).subtype).comap
        (projHom (GaloisField p f) (Fin d → GaloisField p f))).map (GammaL _ _).subtype),
      ∃ (σ : GaloisField p f ≃+* GaloisField p f)
        (gA₁ : Perm (Fin a₁ → GaloisField p f)) (gB₁ : Perm (Fin b₁ → GaloisField p f)),
        (∀ x y, gA₁ (x + y) = gA₁ x + gA₁ y) ∧ (∀ (c : GaloisField p f) x, gA₁ (c • x) = σ c • gA₁ x) ∧
        (∀ x y, gB₁ (x + y) = gB₁ x + gB₁ y) ∧ (∀ (c : GaloisField p f) x, gB₁ (c • x) = σ c • gB₁ x) ∧
        ∀ u w, eA (g (eA.symm (u ⊗ₜ[GaloisField p f] w))) =
          (gA₁ u) ⊗ₜ[GaloisField p f] (gB₁ w)) :
    ∃ ( _ : Nontrivial (Fin a₁ → GaloisField p f))
      ( _ : Nontrivial (Fin (b₁ * b_ext) → GaloisField p f))
      (ι' : (Fin m → ZMod p) ≃+
        TensorProduct (GaloisField p f) (Fin a₁ → GaloisField p f)
          (Fin (b₁ * b_ext) → GaloisField p f)),
      IsTensorSemilinear (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) := by
  classical
  let K := GaloisField p f
  let A := Fin d → K
  let B := Fin b_ext → K
  let _ : Fintype K := Fintype.ofFinite K
  let H_A := πA.range.map (PGammaL K A).subtype
  let G_A := (H_A.comap (projHom K A)).map (GammaL K A).subtype
  let A' := Fin a₁ → K
  let B' := Fin b₁ → K
  let B_n := Fin (b₁ * b_ext) → K
  let instA : Nontrivial A' := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, ha1_pos⟩)⟩⟩
  let _ : Nontrivial B' := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, hb1_pos⟩)⟩⟩
  let instBn : Nontrivial B_n := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by nlinarith⟩)⟩⟩
  let ι_mid : TensorProduct K A B ≃ₗ[K] TensorProduct K A' B_n :=
    (TensorProduct.congr eA (LinearEquiv.refl K B)).trans
      ((TensorProduct.assoc K A' B' B).trans
        (TensorProduct.congr (LinearEquiv.refl K A') (finProdTensorEquiv K b₁ b_ext)))
  let ι' : (Fin m → ZMod p) ≃+ TensorProduct K A' B_n := ι.trans ι_mid.toAddEquiv
  have hmid_tmul : ∀ (u : A') (v : B') (w : B),
      ι_mid ((eA.symm (u ⊗ₜ[K] v)) ⊗ₜ[K] w) = u ⊗ₜ[K] (finProdTensorEquiv K b₁ b_ext (v ⊗ₜ[K] w)) :=
    fun u v w => by
      change (TensorProduct.congr (LinearEquiv.refl K A') (finProdTensorEquiv K b₁ b_ext))
        ((TensorProduct.assoc K A' B' B) ((eA (eA.symm (u ⊗ₜ[K] v))) ⊗ₜ[K] w)) = _
      rw [eA.apply_symm_apply]
      rfl
  refine ⟨instA, instBn, ι', isTensorSemilinear_of_add_split ?_ ?_⟩
  · rintro _ ⟨g₀, hg₀, rfl⟩ x y
    let g_ext : G₀.map (permCongrHom ι.toEquiv).toMonoidHom :=
      ⟨permCongrHom ι.toEquiv g₀, Subgroup.mem_map.2 ⟨g₀, hg₀, rfl⟩⟩
    obtain ⟨_, hadd, _⟩ := ht.le_gammaL g_ext.2
    change ι_mid (g_ext.1 (ι_mid.symm (x + y))) = _
    rw [ι_mid.symm.map_add, hadd, ι_mid.map_add]; rfl
  · intro g' hg'
    obtain ⟨g₀, hg₀, rfl⟩ := Subgroup.mem_map.1 hg'
    let g_ext : G₀.map (permCongrHom ι.toEquiv).toMonoidHom :=
      ⟨permCongrHom ι.toEquiv g₀, Subgroup.mem_map.2 ⟨g₀, hg₀, rfl⟩⟩
    obtain ⟨σ, gA, gB, haA, hsA, haB, hsB, heq_ext⟩ := ht.split g_ext.1 g_ext.2
    have hgA_gam : gA ∈ GammaL K A := ⟨σ, haA, hsA⟩
    have hgB_gam : gB ∈ GammaL K B := ⟨σ, haB, hsB⟩
    have hgA_GA : gA ∈ G_A := by
      have hproj : (πA g_ext : Perm (ℙ K A)) = projPerm ⟨gA, hgA_gam⟩ :=
        (hcompat g_ext σ gA gB hgA_gam hgB_gam heq_ext).1
      exact Subgroup.mem_map.2 ⟨⟨gA, hgA_gam⟩, Subgroup.mem_map.2
        ⟨πA g_ext, MonoidHom.mem_range.2 ⟨g_ext, rfl⟩, hproj⟩, rfl⟩
    obtain ⟨σ', gA', gB', haA', hsA', haB', hsB', heqA'⟩ := hsplit1 gA hgA_GA
    have hσ_eq : σ' = σ := by
      ext c
      let u₀ : A' := Pi.single ⟨0, ha1_pos⟩ (1 : K)
      let v₀ : B' := Pi.single ⟨0, hb1_pos⟩ (1 : K)
      have hu₀_ne : gA' u₀ ≠ 0 := fun h0 => by
        have := gA'.injective (h0.trans (perm_map_zero_of_add gA' haA').symm)
        have hz : u₀ ⟨0, ha1_pos⟩ = 0 := congrFun this ⟨0, ha1_pos⟩
        simp [u₀] at hz
      have hv₀_ne : gB' v₀ ≠ 0 := fun h0 => by
        have huv := gB'.injective (h0.trans (perm_map_zero_of_add gB' haB').symm)
        have hz2 : v₀ ⟨0, hb1_pos⟩ = 0 := congrFun huv ⟨0, hb1_pos⟩
        simp [v₀] at hz2
      obtain ⟨ψ₁, hψ₁⟩ := exists_dual_ne_zero (K := K) hu₀_ne
      obtain ⟨ψ₂, hψ₂⟩ := exists_dual_ne_zero (K := K) hv₀_ne
      let ev : TensorProduct K A' B' →ₗ[K] K :=
        TensorProduct.lift
          { toFun := fun a => (ψ₁ a) • ψ₂
            map_add' := fun a₁ a₂ => by ext b; simp [add_smul]
            map_smul' := fun r a => by ext b; simp [smul_smul] }
      have hev1 : ev (gA' (c • u₀) ⊗ₜ[K] gB' v₀) = σ' c * (ψ₁ (gA' u₀) * ψ₂ (gB' v₀)) := by
        rw [hsA']
        simp [ev, TensorProduct.lift.tmul]
      have hev2 : ev (eA (gA (c • eA.symm (u₀ ⊗ₜ[K] v₀)))) =
          σ c * (ψ₁ (gA' u₀) * ψ₂ (gB' v₀)) := by
        rw [hsA, eA.map_smul, heqA', map_smul, smul_eq_mul]
        congr 1
      have heq_t : gA' (c • u₀) ⊗ₜ[K] gB' v₀ = eA (gA (c • eA.symm (u₀ ⊗ₜ[K] v₀))) := by
        have hc_smul : c • eA.symm (u₀ ⊗ₜ[K] v₀) = eA.symm (c • (u₀ ⊗ₜ[K] v₀)) :=
          (eA.symm.map_smul c (u₀ ⊗ₜ[K] v₀)).symm
        rw [hc_smul, TensorProduct.smul_tmul', heqA']
      rw [heq_t] at hev1
      have hnz : ψ₁ (gA' u₀) * ψ₂ (gB' v₀) ≠ 0 := mul_ne_zero hψ₁ hψ₂
      exact mul_right_cancel₀ hnz (hev1.symm.trans hev2)
    let gBn : Perm B_n := tensorProdPerm σ gB' gB haB' (fun c x => by rw [hsB', hσ_eq]) haB hsB
    have hfwd_add : ∀ x y : B_n, gBn (x + y) = gBn x + gBn y := fun x y => funext fun i => by
      change ∑ j : Fin (b₁ * b_ext), σ (x j + y j) * _ = _
      simp only [map_add, add_mul, Finset.sum_add_distrib]
      rfl
    have hfwd_smul : ∀ (c : K) (x : B_n), gBn (c • x) = σ c • gBn x := fun c x => funext fun i => by
      change ∑ j : Fin (b₁ * b_ext), σ (c * x j) * _ = σ c * ∑ j : Fin (b₁ * b_ext), σ (x j) * _
      simp only [map_mul, mul_assoc, Finset.mul_sum]
    have hfwd_tmul : ∀ (v : B') (w : B),
        gBn (finProdTensorEquiv K b₁ b_ext (v ⊗ₜ[K] w)) =
          finProdTensorEquiv K b₁ b_ext ((gB' v) ⊗ₜ[K] (gB w)) := fun v w => funext fun i => by
      have hexp₁ : gB' v (finProdFinEquiv.symm i).1 =
          ∑ p : Fin b₁, σ (v p) * gB' (Pi.single p (1 : K) : B') (finProdFinEquiv.symm i).1 := by
        have hv : v = ∑ p : Fin b₁, v p • (Pi.single p (1 : K) : B') := by
          ext p; simp [Finset.sum_apply, Pi.single_apply]
        nth_rw 1 [hv]
        have hsum : ∀ (S : Finset (Fin b₁)) (f : Fin b₁ → B'), gB' (∑ p ∈ S, f p) = ∑ p ∈ S, gB' (f p) :=
          fun S f => by
            induction S using Finset.induction_on with
            | empty => exact perm_map_zero_of_add gB' haB'
            | @insert x S hx ih => simp [Finset.sum_insert hx, haB', ih]
        rw [hsum, Finset.sum_apply]
        simp only [hsB', hσ_eq, Pi.smul_apply, smul_eq_mul]
      have hexp₂ : gB w (finProdFinEquiv.symm i).2 =
          ∑ q : Fin b_ext, σ (w q) * gB (Pi.single q (1 : K) : B) (finProdFinEquiv.symm i).2 := by
        have hw : w = ∑ q : Fin b_ext, w q • (Pi.single q (1 : K) : B) := by
          ext q; simp [Finset.sum_apply, Pi.single_apply]
        nth_rw 1 [hw]
        have hsum : ∀ (S : Finset (Fin b_ext)) (f : Fin b_ext → B), gB (∑ q ∈ S, f q) = ∑ q ∈ S, gB (f q) :=
          fun S f => by
            induction S using Finset.induction_on with
            | empty => exact perm_map_zero_of_add gB haB
            | @insert x S hx ih => simp [Finset.sum_insert hx, haB, ih]
        rw [hsum, Finset.sum_apply]
        simp only [hsB, Pi.smul_apply, smul_eq_mul]
      change (∑ j : Fin (b₁ * b_ext), σ (finProdTensorFun K b₁ b_ext (v ⊗ₜ[K] w) j) * _) =
        gB' v (finProdFinEquiv.symm i).1 * gB w (finProdFinEquiv.symm i).2
      rw [← finProdFinEquiv.sum_comp, hexp₁, hexp₂, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only [semilinearMatrixPerm]
      rw [finProdTensorFun_tmul, finProdFinEquiv.symm_apply_apply, map_mul]
      ring
    have hfwd_sum : ∀ (S : Finset (Fin b₁)) (f : Fin b₁ → B_n),
        gBn (∑ i ∈ S, f i) = ∑ i ∈ S, gBn (f i) := fun S f => by
      induction S using Finset.induction_on with
      | empty => exact perm_map_zero_of_add gBn hfwd_add
      | @insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hfwd_add, ih]
    have hsA_fin : ∀ (c : K) (x : A'), gA' (c • x) = σ c • gA' x := fun c x => by
      rw [hsA', hσ_eq]
    refine ⟨σ, gA', gBn, haA', hsA_fin, hfwd_add, hfwd_smul, fun u' w' => ?_⟩
    have hw'_sum : w' = ∑ i : Fin b₁, finProdTensorEquiv K b₁ b_ext
        ((Pi.single i (1 : K) : B') ⊗ₜ[K] fun j => w' (finProdFinEquiv (i, j))) := by
      have h0 := (finProdTensorEquiv K b₁ b_ext).apply_symm_apply w'
      change (finProdTensorEquiv K b₁ b_ext)
        (∑ i : Fin b₁, (Pi.single i (1 : K) : B') ⊗ₜ[K] fun j => w' (finProdFinEquiv (i, j))) = w' at h0
      rw [map_sum] at h0
      exact h0.symm
    nth_rw 1 [hw'_sum]
    rw [TensorProduct.tmul_sum]
    have hg_add_sum : ∀ (S : Finset (Fin b₁)) (f : Fin b₁ → TensorProduct K A' B_n),
        (permCongrHom ι'.toEquiv g₀) (∑ i ∈ S, f i) =
          ∑ i ∈ S, (permCongrHom ι'.toEquiv g₀) (f i) := fun S f => by
      have hadd_g' : ∀ x y : TensorProduct K A' B_n,
          (permCongrHom ι'.toEquiv g₀) (x + y) =
            (permCongrHom ι'.toEquiv g₀) x + (permCongrHom ι'.toEquiv g₀) y := fun x y => by
        obtain ⟨_, hadd_g, _⟩ := ht.le_gammaL g_ext.2
        change ι_mid (g_ext.1 (ι_mid.symm (x + y))) = _
        rw [ι_mid.symm.map_add, hadd_g, ι_mid.map_add]; rfl
      induction S using Finset.induction_on with
      | empty => simpa using perm_map_zero_of_add (permCongrHom ι'.toEquiv g₀) hadd_g'
      | @insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd_g', ih]
    change (permCongrHom ι'.toEquiv g₀) _ = _
    rw [hg_add_sum]
    nth_rw 2 [hw'_sum]
    rw [hfwd_sum, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hterm : ι_mid (g_ext.1 (ι_mid.symm (u' ⊗ₜ[K]
        finProdTensorEquiv K b₁ b_ext ((Pi.single i (1 : K) : B') ⊗ₜ[K]
          fun j => w' (finProdFinEquiv (i, j)))))) =
        (gA' u') ⊗ₜ[K] (gBn (finProdTensorEquiv K b₁ b_ext ((Pi.single i (1 : K) : B') ⊗ₜ[K]
          fun j => w' (finProdFinEquiv (i, j))))) := by
      rw [← hmid_tmul, ι_mid.symm_apply_apply, heq_ext]
      have hgA_uv : gA (eA.symm (u' ⊗ₜ[K] (Pi.single i (1 : K) : B'))) =
          eA.symm ((gA' u') ⊗ₜ[K] (gB' (Pi.single i (1 : K) : B'))) := by
        apply eA.injective
        rw [eA.apply_symm_apply, heqA']
      rw [hgA_uv, hmid_tmul, hfwd_tmul]
    exact hterm

private lemma c4_fha_step {p m f d b_ext : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd8 : 8 ≤ d)
    (hb : 1 ≤ b_ext) (hbd : b_ext ≤ d) (hmd : f * (d * b_ext) = m)
    [Nontrivial (Fin d → GaloisField p f)] [Nontrivial (Fin b_ext → GaloisField p f)]
    {G₀ : Subgroup (Perm (Fin m → ZMod p))}
    (ι : (Fin m → ZMod p) ≃+
      TensorProduct (GaloisField p f) (Fin d → GaloisField p f) (Fin b_ext → GaloisField p f))
    (ht : IsTensorSemilinear (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (πA : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p f) (Fin d → GaloisField p f))
    (πB : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p f) (Fin b_ext → GaloisField p f))
    (hcompat : ∀ (g : G₀.map (permCongrHom ι.toEquiv).toMonoidHom)
      (σ : GaloisField p f ≃+* GaloisField p f)
      (gA : Perm (Fin d → GaloisField p f)) (gB : Perm (Fin b_ext → GaloisField p f))
      (hgA : gA ∈ GammaL (GaloisField p f) (Fin d → GaloisField p f))
      (hgB : gB ∈ GammaL (GaloisField p f) (Fin b_ext → GaloisField p f)),
      (∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField p f] w) = (gA u) ⊗ₜ[GaloisField p f] (gB w)) →
      (πA g : Perm (ℙ (GaloisField p f) (Fin d → GaloisField p f))) = projPerm ⟨gA, hgA⟩ ∧
      (πB g : Perm (ℙ (GaloisField p f) (Fin b_ext → GaloisField p f))) = projPerm ⟨gB, hgB⟩)
    (hBig : (p ^ f) ^ (8 * d * b_ext) < Nat.card (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (hC4 : IsAschbacherC4 (K := GaloisField p f)
      (((πA.range.map (PGammaL _ _).subtype).comap
        (projHom (GaloisField p f) (Fin d → GaloisField p f))).map (GammaL _ _).subtype))
    (ih_d : ∀ d' < d, 1 ≤ d' → ∀ f' b' : ℕ, 1 ≤ f' → 1 ≤ b' → b' ≤ d' →
      f' * (d' * b') = m →
      ∀ [Nontrivial (Fin d' → GaloisField p f')] [Nontrivial (Fin b' → GaloisField p f')]
        (ι' : (Fin m → ZMod p) ≃+
          TensorProduct (GaloisField p f') (Fin d' → GaloisField p f') (Fin b' → GaloisField p f')),
        IsTensorSemilinear (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) →
        (p ^ f') ^ (8 * d' * b') < Nat.card (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) →
        IsLinearlyImprimitive (K := ZMod p) G₀ ∨ IsInF3 G₀) :
    IsLinearlyImprimitive (K := ZMod p) G₀ ∨ IsInF3 G₀ := by
  classical
  let K := GaloisField p f
  let A := Fin d → K
  let B := Fin b_ext → K
  let _ : Fintype K := Fintype.ofFinite K
  let H_A := πA.range.map (PGammaL K A).subtype
  let G_A := (H_A.comap (projHom K A)).map (GammaL K A).subtype
  obtain ⟨A₀, B₀, _, _, _, _, ι₀, ha₀, hb₀, hsplit₀⟩ := hC4
  let dA₀ := Module.finrank K A₀
  let dB₀ := Module.finrank K B₀
  have hprod₀ : dA₀ * dB₀ = d := by
    have h1 : Module.finrank K A = Module.finrank K (TensorProduct K A₀ B₀) := ι₀.finrank_eq
    rw [Module.finrank_fin_fun, Module.finrank_tensorProduct] at h1
    exact h1.symm
  have hnorm : ∃ (a₁ b₁ : ℕ), 2 ≤ b₁ ∧ b₁ ≤ a₁ ∧ a₁ * b₁ = d ∧
      ∃ (eA : A ≃ₗ[K] TensorProduct K (Fin a₁ → K) (Fin b₁ → K)),
        ∀ g ∈ G_A, ∃ (σ : K ≃+* K) (gA₁ : Perm (Fin a₁ → K)) (gB₁ : Perm (Fin b₁ → K)),
          (∀ x y, gA₁ (x + y) = gA₁ x + gA₁ y) ∧ (∀ (c : K) x, gA₁ (c • x) = σ c • gA₁ x) ∧
          (∀ x y, gB₁ (x + y) = gB₁ x + gB₁ y) ∧ (∀ (c : K) x, gB₁ (c • x) = σ c • gB₁ x) ∧
          ∀ u w, eA (g (eA.symm (u ⊗ₜ[K] w))) = (gA₁ u) ⊗ₜ[K] (gB₁ w) := by
    let _ : FiniteDimensional K A₀ := FiniteDimensional.of_finrank_pos (Nat.lt_of_lt_of_le (by norm_num) ha₀)
    let _ : FiniteDimensional K B₀ := FiniteDimensional.of_finrank_pos (Nat.lt_of_lt_of_le (by norm_num) hb₀)
    let bA₀ := Module.finBasis K A₀
    let bB₀ := Module.finBasis K B₀
    by_cases hle₀ : dB₀ ≤ dA₀
    · let eA : A ≃ₗ[K] TensorProduct K (Fin dA₀ → K) (Fin dB₀ → K) :=
        ι₀.trans (TensorProduct.congr bA₀.equivFun bB₀.equivFun)
      refine ⟨dA₀, dB₀, hb₀, hle₀, hprod₀, eA, fun g hg => ?_⟩
      obtain ⟨σ, gA₀, gB₀, ha1, hs1, ha2, hs2, heq⟩ := hsplit₀ g hg
      let gA₁ : Perm (Fin dA₀ → K) := (permCongrHom bA₀.equivFun.toEquiv) gA₀
      let gB₁ : Perm (Fin dB₀ → K) := (permCongrHom bB₀.equivFun.toEquiv) gB₀
      refine ⟨σ, gA₁, gB₁,
        fun x y => by
          change bA₀.equivFun (gA₀ (bA₀.equivFun.symm (x + y))) =
            bA₀.equivFun (gA₀ (bA₀.equivFun.symm x)) + bA₀.equivFun (gA₀ (bA₀.equivFun.symm y))
          rw [LinearEquiv.map_add, ha1, LinearEquiv.map_add],
        fun c x => by
          change bA₀.equivFun (gA₀ (bA₀.equivFun.symm (c • x))) =
            σ c • bA₀.equivFun (gA₀ (bA₀.equivFun.symm x))
          rw [LinearEquiv.map_smul, hs1, LinearEquiv.map_smul],
        fun x y => by
          change bB₀.equivFun (gB₀ (bB₀.equivFun.symm (x + y))) =
            bB₀.equivFun (gB₀ (bB₀.equivFun.symm x)) + bB₀.equivFun (gB₀ (bB₀.equivFun.symm y))
          rw [LinearEquiv.map_add, ha2, LinearEquiv.map_add],
        fun c x => by
          change bB₀.equivFun (gB₀ (bB₀.equivFun.symm (c • x))) =
            σ c • bB₀.equivFun (gB₀ (bB₀.equivFun.symm x))
          rw [LinearEquiv.map_smul, hs2, LinearEquiv.map_smul],
        fun u w => ?_⟩
      change TensorProduct.congr bA₀.equivFun bB₀.equivFun
          (ι₀ (g (ι₀.symm ((TensorProduct.congr bA₀.equivFun bB₀.equivFun).symm (u ⊗ₜ[K] w))))) = _
      change TensorProduct.congr bA₀.equivFun bB₀.equivFun
          (ι₀ (g (ι₀.symm ((bA₀.equivFun.symm u) ⊗ₜ[K] (bB₀.equivFun.symm w))))) = _
      rw [heq]
      rfl
    · let eA : A ≃ₗ[K] TensorProduct K (Fin dB₀ → K) (Fin dA₀ → K) :=
        ι₀.trans ((TensorProduct.comm K A₀ B₀).trans (TensorProduct.congr bB₀.equivFun bA₀.equivFun))
      refine ⟨dB₀, dA₀, ha₀, by omega, by rw [mul_comm]; exact hprod₀, eA, fun g hg => ?_⟩
      obtain ⟨σ, gA₀, gB₀, ha1, hs1, ha2, hs2, heq⟩ := hsplit₀ g hg
      let gA₁ : Perm (Fin dB₀ → K) := (permCongrHom bB₀.equivFun.toEquiv) gB₀
      let gB₁ : Perm (Fin dA₀ → K) := (permCongrHom bA₀.equivFun.toEquiv) gA₀
      refine ⟨σ, gA₁, gB₁,
        fun x y => by
          change bB₀.equivFun (gB₀ (bB₀.equivFun.symm (x + y))) =
            bB₀.equivFun (gB₀ (bB₀.equivFun.symm x)) + bB₀.equivFun (gB₀ (bB₀.equivFun.symm y))
          rw [LinearEquiv.map_add, ha2, LinearEquiv.map_add],
        fun c x => by
          change bB₀.equivFun (gB₀ (bB₀.equivFun.symm (c • x))) =
            σ c • bB₀.equivFun (gB₀ (bB₀.equivFun.symm x))
          rw [LinearEquiv.map_smul, hs2, LinearEquiv.map_smul],
        fun x y => by
          change bA₀.equivFun (gA₀ (bA₀.equivFun.symm (x + y))) =
            bA₀.equivFun (gA₀ (bA₀.equivFun.symm x)) + bA₀.equivFun (gA₀ (bA₀.equivFun.symm y))
          rw [LinearEquiv.map_add, ha1, LinearEquiv.map_add],
        fun c x => by
          change bA₀.equivFun (gA₀ (bA₀.equivFun.symm (c • x))) =
            σ c • bA₀.equivFun (gA₀ (bA₀.equivFun.symm x))
          rw [LinearEquiv.map_smul, hs1, LinearEquiv.map_smul],
        fun u w => ?_⟩
      change TensorProduct.congr bB₀.equivFun bA₀.equivFun
          (TensorProduct.comm K A₀ B₀ (ι₀ (g (ι₀.symm ((TensorProduct.comm K A₀ B₀).symm
            ((bB₀.equivFun.symm u) ⊗ₜ[K] (bA₀.equivFun.symm w))))))) = _
      change TensorProduct.congr bB₀.equivFun bA₀.equivFun
          (TensorProduct.comm K A₀ B₀ (ι₀ (g (ι₀.symm ((bA₀.equivFun.symm w) ⊗ₜ[K] (bB₀.equivFun.symm u)))))) = _
      rw [heq]
      rfl
  obtain ⟨a₁, b₁, hb1_2, hba1, hab1, eA, hsplit1⟩ := hnorm
  have ha1_pos : 1 ≤ a₁ := by omega
  have ha1_lt : a₁ < d := by nlinarith
  let A' := Fin a₁ → K
  let B' := Fin b₁ → K
  let _ : Nontrivial A' := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, ha1_pos⟩)⟩⟩
  let _ : Nontrivial B' := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  by_cases hbig_a : b₁ * b_ext ≤ a₁
  · obtain ⟨instA, instBn, ι', ht'⟩ := c4_pos_lift hf hb ι ht πA πB hcompat
      a₁ b₁ ha1_pos (by omega) eA hsplit1
    let _ := instA
    let _ := instBn
    have hBig' : (p ^ f) ^ (8 * a₁ * (b₁ * b_ext)) < Nat.card (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) := by
      have hcard_eq : Nat.card (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) =
          Nat.card (G₀.map (permCongrHom ι.toEquiv).toMonoidHom) := by
        rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ (permCongrHom ι'.toEquiv).injective).symm.toEquiv,
          Nat.card_congr (Subgroup.equivMapOfInjective _ _ (permCongrHom ι.toEquiv).injective).symm.toEquiv]
      have hpow_eq : (p ^ f) ^ (8 * a₁ * (b₁ * b_ext)) = (p ^ f) ^ (8 * d * b_ext) := by
        congr 1
        calc 8 * a₁ * (b₁ * b_ext) = 8 * (a₁ * b₁) * b_ext := by ring
          _ = 8 * d * b_ext := by rw [hab1]
      rw [hcard_eq, hpow_eq]; exact hBig
    exact ih_d a₁ ha1_lt ha1_pos f (b₁ * b_ext) hf (by nlinarith) hbig_a
      (by rw [← hab1] at hmd; linarith) ι' ht' hBig'
  · let G_AB := G_A.map (permCongrHom eA.toEquiv).toMonoidHom
    have ht_AB : IsTensorSemilinear G_AB := by
      refine isTensorSemilinear_of_add_split ?_ ?_
      · rintro _ ⟨gA, hgA, rfl⟩ x y
        obtain ⟨y', -, hy'⟩ := Subgroup.mem_map.1 hgA
        obtain ⟨_, hadd, _⟩ := (hy' ▸ y'.2 : gA ∈ GammaL K A)
        change eA (gA (eA.symm (x + y))) = _
        rw [eA.symm.map_add, hadd, eA.map_add]; rfl
      · intro g hg
        obtain ⟨gA, hgA, rfl⟩ := Subgroup.mem_map.1 hg
        exact hsplit1 gA hgA
    obtain ⟨πA', πB', hcompat'⟩ := isTensor_projHoms (K := K) (A := A') (B := B') ht_AB
    let H_A' := πA'.range.map (PGammaL K A').subtype
    let G_A' := (H_A'.comap (projHom K A')).map (GammaL K A').subtype
    have hle_AB : Nat.card G_AB ≤ Nat.card G_A' * Nat.card (PGammaL K B') :=
      isTensor_card_le (K := K) (A := A') (B := B') (by rw [Module.finrank_fin_fun]; omega)
        ht_AB πA' πB' hcompat'
    have hGA_lt : Nat.card G_A' < (p ^ f) ^ (a₁ * a₁ + 1) := by
      have hGA'_sub : G_A' ≤ GammaL K A' := by
        rintro g ⟨y, -, hy⟩; rw [← hy]; exact y.2
      have hle_gam : Nat.card G_A' ≤ Nat.card (GammaL K A') :=
        Nat.card_le_card_of_injective (Subgroup.inclusion hGA'_sub)
          (Subgroup.inclusion_injective hGA'_sub)
      exact lt_of_le_of_lt hle_gam (card_GammaL_lt_pow_succ (p := p) (f := f) (d := a₁) hf ha1_pos)
    have hPG_B'_lt : Nat.card (PGammaL K B') < (p ^ f) ^ (b₁ * b₁) :=
      card_PGammaL_lt_pow (p := p) (f := f) (d := b₁) hf hb1_2
    have hb2 : 2 ≤ b_ext := by nlinarith
    have hPG_B_lt : Nat.card (PGammaL K B) < (p ^ f) ^ (b_ext * b_ext) :=
      card_PGammaL_lt_pow (p := p) (f := f) (d := b_ext) hf hb2
    have hle_ext : Nat.card (G₀.map (permCongrHom ι.toEquiv).toMonoidHom) ≤
        Nat.card G_A * Nat.card (PGammaL K B) :=
      isTensor_card_le (K := K) (A := A) (B := B) (by rw [Module.finrank_fin_fun]; omega)
        ht πA πB hcompat
    have hcard_GAB : Nat.card G_AB = Nat.card G_A :=
      Nat.card_congr (Subgroup.equivMapOfInjective _ _ (permCongrHom eA.toEquiv).injective).symm.toEquiv
    have hqpos : 0 < p ^ f := pow_pos (Fact.out : p.Prime).pos f
    have hposB' : 0 < Nat.card (PGammaL K B') := Nat.card_pos
    have hposB : 0 < Nat.card (PGammaL K B) := Nat.card_pos
    have hbound : Nat.card (G₀.map (permCongrHom ι.toEquiv).toMonoidHom) < (p ^ f) ^ (8 * d * b_ext) := by
      have hG_A_lt : Nat.card G_A < (p ^ f) ^ (a₁ * a₁ + 1 + b₁ * b₁) := by
        rw [← hcard_GAB]
        calc Nat.card G_AB ≤ Nat.card G_A' * Nat.card (PGammaL K B') := hle_AB
          _ < (p ^ f) ^ (a₁ * a₁ + 1) * (p ^ f) ^ (b₁ * b₁) := by
              have h1 := Nat.mul_lt_mul_of_pos_right hGA_lt hposB'
              have h2 := Nat.mul_lt_mul_of_pos_left hPG_B'_lt (pow_pos hqpos (a₁ * a₁ + 1))
              exact h1.trans h2
          _ = (p ^ f) ^ (a₁ * a₁ + 1 + b₁ * b₁) := by rw [← pow_add]
      have hexp : (a₁ * a₁ + 1 + b₁ * b₁) + b_ext * b_ext ≤ 8 * d * b_ext := by
        have h1 : a₁ * a₁ ≤ a₁ * (b₁ * b_ext) := Nat.mul_le_mul_left a₁ (by omega)
        have h2 : a₁ * (b₁ * b_ext) = d * b_ext := by rw [← hab1]; ring
        have h3 : b₁ * b₁ ≤ a₁ * a₁ := Nat.mul_le_mul hba1 hba1
        have h4 : b_ext * b_ext ≤ d * b_ext := Nat.mul_le_mul_right b_ext hbd
        nlinarith
      calc Nat.card (G₀.map (permCongrHom ι.toEquiv).toMonoidHom)
          ≤ Nat.card G_A * Nat.card (PGammaL K B) := hle_ext
        _ < (p ^ f) ^ (a₁ * a₁ + 1 + b₁ * b₁) * (p ^ f) ^ (b_ext * b_ext) := by
            have h1 := Nat.mul_lt_mul_of_pos_right hG_A_lt hposB
            have h2 := Nat.mul_lt_mul_of_pos_left hPG_B_lt (pow_pos hqpos (a₁ * a₁ + 1 + b₁ * b₁))
            exact h1.trans h2
        _ = (p ^ f) ^ ((a₁ * a₁ + 1 + b₁ * b₁) + b_ext * b_ext) := by rw [← pow_add]
        _ ≤ (p ^ f) ^ (8 * d * b_ext) := Nat.pow_le_pow_right hqpos hexp
    exact absurd hBig (not_lt_of_gt hbound)

private lemma c5_neg_card_bound {p f d f₀ r : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd : 1 ≤ d)
    (hf₀_ge : 1 ≤ f₀) (hfr : f₀ * r = f)
    (K₀ : Subfield (GaloisField p f)) (V₀ : Submodule K₀ (Fin d → GaloisField p f))
    (hV₀_span : Submodule.span (GaloisField p f) (V₀ : Set (Fin d → GaloisField p f)) = ⊤)
    (hV₀_dim : Module.finrank K₀ V₀ = d) (hK₀_card : Nat.card K₀ = p ^ f₀) (eK₀ : K₀ ≃+* GaloisField p f₀)
    (hσ_pres : ∀ (σ : GaloisField p f ≃+* GaloisField p f) (x : GaloisField p f), x ∈ K₀ → σ x ∈ K₀)
    {G_A : Subgroup (Perm (Fin d → GaloisField p f))} (hGA_gam : G_A ≤ GammaL (GaloisField p f) (Fin d → GaloisField p f))
    (hV₀_stab : ∀ g ∈ G_A, ∃ c : (GaloisField p f)ˣ,
      g '' (V₀ : Set (Fin d → GaloisField p f)) = (fun v => (c : GaloisField p f) • v) '' (V₀ : Set _)) :
    Nat.card G_A < (p ^ f₀) ^ (2 * r + d * d + 1) := by
  classical
  let K := GaloisField p f
  let A := Fin d → K
  let K_n := GaloisField p f₀
  let A_n := Fin d → K_n
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype K₀ := Fintype.ofFinite K₀
  let _ : Fintype K_n := Fintype.ofFinite K_n
  let _ : Nontrivial A_n := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, hd⟩)⟩⟩
  let _ : Finite (K ≃+* K) := Finite.of_injective _ DFunLike.coe_injective
  let bV₀ : Module.Basis (Fin d) K₀ V₀ := Module.finBasisOfFinrankEq K₀ V₀ hV₀_dim
  have hbV₀_span : Submodule.span K (Set.range fun i => (bV₀ i : A)) = ⊤ := by
    rw [eq_top_iff, ← hV₀_span, Submodule.span_le]
    intro x hx
    have hx_sub : (⟨x, hx⟩ : V₀) ∈ Submodule.span K₀ (Set.range bV₀) := by
      rw [bV₀.span_eq]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hx_sub
    change x ∈ Submodule.span K (Set.range fun i => (bV₀ i : A))
    rw [Submodule.mem_span_range_iff_exists_fun]
    obtain ⟨c, hc⟩ := hx_sub
    have hcoe : ∀ (r : K₀) (w : V₀), ((r • w : V₀) : A) = (r : K) • (w : A) := fun _ _ => rfl
    have hc_val : ((∑ i : Fin d, c i • bV₀ i : V₀) : A) = x := congrArg Subtype.val hc
    refine ⟨fun i => (c i : K), ?_⟩
    rw [← hc_val, Submodule.coe_sum]
    simp only [hcoe]
  let eV0 : V₀ ≃+ A_n :=
    bV₀.equivFun.toAddEquiv.trans (AddEquiv.piCongrRight fun _ => eK₀.toAddEquiv)
  have heV0_smul : ∀ (k₀ : K₀) (v : V₀), eV0 (k₀ • v) = eK₀ k₀ • eV0 v := fun k₀ v => by
    ext i
    change eK₀ (bV₀.equivFun (k₀ • v) i) = eK₀ k₀ * eK₀ (bV₀.equivFun v i)
    rw [bV₀.equivFun.map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
  let σOf : G_A → K ≃+* K := fun g => Classical.choose (hGA_gam g.2)
  let cOf : G_A → Kˣ := fun g => Classical.choose (hV₀_stab g.1 g.2)
  have hcOf : ∀ g : G_A, g.1 '' (V₀ : Set A) = (fun v => (cOf g : K) • v) '' (V₀ : Set A) :=
    fun g => Classical.choose_spec (hV₀_stab g.1 g.2)
  have hgamOf : ∀ g : G_A, (∀ x y : A, g.1 (x + y) = g.1 x + g.1 y) ∧
      (∀ (a : K) (x : A), g.1 (a • x) = σOf g a • g.1 x) :=
    fun g => Classical.choose_spec (hGA_gam g.2)
  have hV0_fwd : ∀ (g : G_A) (v : V₀), ((cOf g)⁻¹ : Kˣ).1 • g.1 v.1 ∈ V₀ := fun g v => by
    obtain ⟨w, hw, hweq⟩ := (hcOf g ▸ ⟨v.1, v.2, rfl⟩ :
      g.1 v.1 ∈ (fun w => (cOf g : K) • w) '' (V₀ : Set A))
    rw [← hweq, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    exact hw
  have hV0_bwd : ∀ (g : G_A) (v : V₀), g.1⁻¹ ((cOf g : K) • v.1) ∈ V₀ := fun g v => by
    have hmem : (cOf g : K) • v.1 ∈ g.1 '' (V₀ : Set A) := hcOf g ▸ ⟨v.1, v.2, rfl⟩
    obtain ⟨w, hw, hweq⟩ := hmem
    rwa [← hweq, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
  let gV0Of : G_A → Perm V₀ := fun g =>
    { toFun := fun v => ⟨((cOf g)⁻¹ : Kˣ).1 • g.1 v.1, hV0_fwd g v⟩
      invFun := fun v => ⟨g.1⁻¹ ((cOf g : K) • v.1), hV0_bwd g v⟩
      left_inv := fun v => Subtype.ext (by
        change g.1⁻¹ ((cOf g : K) • (((cOf g)⁻¹ : Kˣ).1 • g.1 v.1)) = v.1
        rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul,
          ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply])
      right_inv := fun v => Subtype.ext (by
        change ((cOf g)⁻¹ : Kˣ).1 • g.1 (g.1⁻¹ ((cOf g : K) • v.1)) = v.1
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, smul_smul, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, one_smul]) }
  let gamV0Of : G_A → GammaL K_n A_n := fun g =>
    let σ := σOf g
    let c := cOf g
    let σ₀ : K₀ ≃+* K₀ :=
      { toFun := fun x => ⟨σ x.1, hσ_pres σ x.1 x.2⟩
        invFun := fun x => ⟨σ.symm x.1, hσ_pres σ.symm x.1 x.2⟩
        left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
        right_inv := fun x => Subtype.ext (σ.apply_symm_apply x.1)
        map_mul' := fun x y => Subtype.ext (σ.map_mul x.1 y.1)
        map_add' := fun x y => Subtype.ext (σ.map_add x.1 y.1) }
    let σ_n : K_n ≃+* K_n := (eK₀.symm.trans σ₀).trans eK₀
    let gA_n : Perm A_n := (permCongrHom eV0.toEquiv) (gV0Of g)
    have hgA_n_add : ∀ x y : A_n, gA_n (x + y) = gA_n x + gA_n y := fun x y => by
      change eV0 (gV0Of g (eV0.symm (x + y))) = _
      have hga : ∀ u v : V₀, gV0Of g (u + v) = gV0Of g u + gV0Of g v := fun u v => Subtype.ext (by
        change ((c⁻¹ : Kˣ).1 • g.1 (u.1 + v.1)) =
          ((c⁻¹ : Kˣ).1 • g.1 u.1) + ((c⁻¹ : Kˣ).1 • g.1 v.1)
        rw [(hgamOf g).1, smul_add])
      rw [eV0.symm.map_add, hga, eV0.map_add]; rfl
    have hgA_n_smul : ∀ (a : K_n) (x : A_n), gA_n (a • x) = σ_n a • gA_n x := fun a x => by
      have he_sm : eV0.symm (a • x) = eK₀.symm a • eV0.symm x := by
        apply eV0.injective
        rw [eV0.apply_symm_apply, heV0_smul, eK₀.apply_symm_apply, eV0.apply_symm_apply]
      have hgs : ∀ (k₀ : K₀) (v : V₀), gV0Of g (k₀ • v) = σ₀ k₀ • gV0Of g v := fun k₀ v => Subtype.ext (by
        change ((c⁻¹ : Kˣ).1 • g.1 ((k₀ : K) • v.1)) = (σ₀ k₀ : K) • ((c⁻¹ : Kˣ).1 • g.1 v.1)
        rw [(hgamOf g).2, smul_comm (c⁻¹ : Kˣ).1 (σ k₀.1)]; rfl)
      change eV0 (gV0Of g (eV0.symm (a • x))) = _
      rw [he_sm, hgs, heV0_smul]; rfl
    ⟨gA_n, σ_n, hgA_n_add, hgA_n_smul⟩
  let φ : G_A → (K ≃+* K) × Kˣ × GammaL K_n A_n := fun g => (σOf g, cOf g, gamV0Of g)
  have hφ_inj : Function.Injective φ := by
    intro g₁ g₂ h
    have hσ₁₂ : σOf g₁ = σOf g₂ := congrArg Prod.fst h
    have hc₁₂ : cOf g₁ = cOf g₂ := congrArg Prod.fst (congrArg Prod.snd h)
    have hperm_eq : (permCongrHom eV0.toEquiv) (gV0Of g₁) = (permCongrHom eV0.toEquiv) (gV0Of g₂) :=
      congrArg (fun z : GammaL K_n A_n => (z : Perm A_n)) (congrArg Prod.snd (congrArg Prod.snd h))
    have hgV0_eq : gV0Of g₁ = gV0Of g₂ := (permCongrHom eV0.toEquiv).injective hperm_eq
    have hV0_eq : ∀ v : V₀, g₁.1 v.1 = g₂.1 v.1 := fun v => by
      have hv := congrArg (fun p : Perm V₀ => (p v).1) hgV0_eq
      change ((cOf g₁)⁻¹ : Kˣ).1 • g₁.1 v.1 = ((cOf g₂)⁻¹ : Kˣ).1 • g₂.1 v.1 at hv
      rw [hc₁₂] at hv
      have hv' := congrArg (fun x : A => (cOf g₂ : K) • x) hv
      simpa [smul_smul, ← Units.val_mul] using hv'
    let W : Submodule K A :=
      { carrier := {x : A | g₁.1 x = g₂.1 x}
        zero_mem' := by
          change g₁.1 0 = g₂.1 0
          rw [perm_map_zero_of_add g₁.1 (hgamOf g₁).1, perm_map_zero_of_add g₂.1 (hgamOf g₂).1]
        add_mem' := fun {x y} hx hy => by
          change g₁.1 (x + y) = g₂.1 (x + y)
          rw [(hgamOf g₁).1, (hgamOf g₂).1, hx, hy]
        smul_mem' := fun a {x} hx => by
          change g₁.1 (a • x) = g₂.1 (a • x)
          rw [(hgamOf g₁).2, (hgamOf g₂).2, hσ₁₂, hx] }
    have hW_top : W = ⊤ := by
      rw [eq_top_iff, ← hbV₀_span, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hV0_eq (bV₀ i)
    apply Subtype.ext; apply Equiv.ext; intro x
    have hxW : x ∈ W := hW_top ▸ Submodule.mem_top
    exact hxW
  have hcard_le : Nat.card G_A ≤
      Nat.card (K ≃+* K) * Nat.card Kˣ * Nat.card (GammaL K_n A_n) := by
    simpa [Nat.card_prod, mul_assoc] using Nat.card_le_card_of_injective φ hφ_inj
  have hAut : Nat.card (K ≃+* K) = f := card_ringAut_galoisField p (by omega : f ≠ 0)
  have hUnits : Nat.card Kˣ = p ^ f - 1 := card_units_galoisField_eq p f hf
  have hGam : Nat.card (GammaL K_n A_n) < (p ^ f₀) ^ (d * d + 1) :=
    card_GammaL_lt_pow_succ (p := p) (f := f₀) (d := d) hf₀_ge hd
  have hqpos : 0 < p ^ f := pow_pos (Fact.out : p.Prime).pos f
  have hf_le : f ≤ p ^ f := by
    have := le_prime_pow_sub_one (Fact.out : p.Prime).two_le hf; omega
  have hU_le : p ^ f - 1 ≤ p ^ f := Nat.sub_le _ _
  calc Nat.card G_A
      ≤ f * (p ^ f - 1) * Nat.card (GammaL K_n A_n) := by
        rw [hAut, hUnits] at hcard_le; exact hcard_le
    _ ≤ (p ^ f) * (p ^ f) * Nat.card (GammaL K_n A_n) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hf_le hU_le)
    _ < (p ^ f) * (p ^ f) * (p ^ f₀) ^ (d * d + 1) :=
        Nat.mul_lt_mul_of_pos_left hGam (mul_pos hqpos hqpos)
    _ = (p ^ f₀) ^ (2 * r + d * d + 1) := by
        have hpow_f : p ^ f = (p ^ f₀) ^ r := by rw [← hfr, pow_mul]
        rw [hpow_f, ← pow_add, ← pow_add]
        congr 1; ring

private lemma c5_pos_lift {p m f d b_ext f₀ r : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd : 1 ≤ d)
    (hb : 1 ≤ b_ext) (hf₀_ge : 1 ≤ f₀) (hr2 : 2 ≤ r) (hfr : f₀ * r = f)
    (K₀ : Subfield (GaloisField p f)) (V₀ : Submodule K₀ (Fin d → GaloisField p f))
    (hV₀_span : Submodule.span (GaloisField p f) (V₀ : Set (Fin d → GaloisField p f)) = ⊤)
    (hV₀_dim : Module.finrank K₀ V₀ = d) (hK₀_card : Nat.card K₀ = p ^ f₀) (eK₀ : K₀ ≃+* GaloisField p f₀)
    (hσ_pres : ∀ (σ : GaloisField p f ≃+* GaloisField p f) (x : GaloisField p f), x ∈ K₀ → σ x ∈ K₀)
    [Nontrivial (Fin d → GaloisField p f)] [Nontrivial (Fin b_ext → GaloisField p f)]
    {G₀ : Subgroup (Perm (Fin m → ZMod p))}
    (ι : (Fin m → ZMod p) ≃+
      TensorProduct (GaloisField p f) (Fin d → GaloisField p f) (Fin b_ext → GaloisField p f))
    (ht : IsTensorSemilinear (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (πA : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p f) (Fin d → GaloisField p f))
    (πB : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p f) (Fin b_ext → GaloisField p f))
    (hcompat : ∀ (g : G₀.map (permCongrHom ι.toEquiv).toMonoidHom)
      (σ : GaloisField p f ≃+* GaloisField p f)
      (gA : Perm (Fin d → GaloisField p f)) (gB : Perm (Fin b_ext → GaloisField p f))
      (hgA : gA ∈ GammaL (GaloisField p f) (Fin d → GaloisField p f))
      (hgB : gB ∈ GammaL (GaloisField p f) (Fin b_ext → GaloisField p f)),
      (∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField p f] w) = (gA u) ⊗ₜ[GaloisField p f] (gB w)) →
      (πA g : Perm (ℙ (GaloisField p f) (Fin d → GaloisField p f))) = projPerm ⟨gA, hgA⟩ ∧
      (πB g : Perm (ℙ (GaloisField p f) (Fin b_ext → GaloisField p f))) = projPerm ⟨gB, hgB⟩)
    (hV₀_stab : ∀ g ∈ (((πA.range.map (PGammaL _ _).subtype).comap
        (projHom (GaloisField p f) (Fin d → GaloisField p f))).map (GammaL _ _).subtype),
      ∃ c : (GaloisField p f)ˣ,
        g '' (V₀ : Set (Fin d → GaloisField p f)) =
          (fun v => (c : GaloisField p f) • v) '' (V₀ : Set _)) :
    ∃ ( _ : Nontrivial (Fin d → GaloisField p f₀))
      ( _ : Nontrivial (Fin (r * b_ext) → GaloisField p f₀))
      (ι' : (Fin m → ZMod p) ≃+
        TensorProduct (GaloisField p f₀) (Fin d → GaloisField p f₀)
          (Fin (r * b_ext) → GaloisField p f₀)),
      IsTensorSemilinear (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) := by
  classical
  let K := GaloisField p f
  let A := Fin d → K
  let B := Fin b_ext → K
  let K_n := GaloisField p f₀
  let A_n := Fin d → K_n
  let B_n := Fin (r * b_ext) → K_n
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype K₀ := Fintype.ofFinite K₀
  let _ : Fintype K_n := Fintype.ofFinite K_n
  let H_A := πA.range.map (PGammaL K A).subtype
  let G_A := (H_A.comap (projHom K A)).map (GammaL K A).subtype
  let bV₀ : Module.Basis (Fin d) K₀ V₀ := Module.finBasisOfFinrankEq K₀ V₀ hV₀_dim
  have hcoe : ∀ (r' : K₀) (w : V₀), ((r' • w : V₀) : A) = (r' : K) • (w : A) := fun _ _ => rfl
  have hbV₀_span : Submodule.span K (Set.range fun i => (bV₀ i : A)) = ⊤ := by
    rw [eq_top_iff, ← hV₀_span, Submodule.span_le]
    intro x hx
    have hx_sub : (⟨x, hx⟩ : V₀) ∈ Submodule.span K₀ (Set.range bV₀) := by
      rw [bV₀.span_eq]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hx_sub
    change x ∈ Submodule.span K (Set.range fun i => (bV₀ i : A))
    rw [Submodule.mem_span_range_iff_exists_fun]
    obtain ⟨c, hc⟩ := hx_sub
    have hc_val : ((∑ i : Fin d, c i • bV₀ i : V₀) : A) = x := congrArg Subtype.val hc
    refine ⟨fun i => (c i : K), ?_⟩
    rw [← hc_val, Submodule.coe_sum]
    simp only [hcoe]
  have hbV₀_li : LinearIndependent K (fun i => (bV₀ i : A)) := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ ?_
    · rw [hbV₀_span]
    · rw [Fintype.card_fin, Module.finrank_fin_fun]
  let bA : Module.Basis (Fin d) K A := Module.Basis.mk hbV₀_li (by rw [hbV₀_span])
  have hbA_apply : ∀ i : Fin d, bA i = (bV₀ i : A) := fun i => Module.Basis.mk_apply _ _ i
  let instA : Nontrivial A_n := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, hd⟩)⟩⟩
  let instB : Nontrivial B_n := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by nlinarith⟩)⟩⟩
  have hr_dim : Module.finrank K₀ K = r := by
    have hK_card : Fintype.card K = p ^ f := by
      rw [Fintype.card_eq_nat_card, GaloisField.card p f (by omega)]
    have hK0_card : Fintype.card K₀ = p ^ f₀ := by
      rw [← Nat.card_eq_fintype_card, hK₀_card]
    have hpow := Module.natCard_eq_pow_finrank (K := K₀) (V := K)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hK_card, hK0_card, ← pow_mul] at hpow
    have h2p : 2 ≤ p := (Fact.out : p.Prime).two_le
    have h1_lt : 1 < p := by omega
    have heq := Nat.pow_right_injective h1_lt hpow
    nlinarith
  have _ : FiniteDimensional K₀ K := FiniteDimensional.of_finrank_pos (by omega)
  let bK : Module.Basis (Fin r) K₀ K := Module.finBasisOfFinrankEq K₀ K hr_dim
  let eK_n : K ≃+ (Fin r → K_n) :=
    bK.equivFun.toAddEquiv.trans (AddEquiv.piCongrRight fun _ => eK₀.toAddEquiv)
  have heK_n_smul : ∀ (k₀ : K₀) (x : K), eK_n ((k₀ : K) * x) = eK₀ k₀ • eK_n x := fun k₀ x => by
    ext i
    change eK₀ (bK.equivFun (k₀ • x) i) = eK₀ k₀ * eK₀ (bK.equivFun x i)
    rw [bK.equivFun.map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
  let eB_fun : B ≃+ (Fin (b_ext * r) → K_n) :=
    (AddEquiv.piCongrRight fun _ => eK_n).trans
      { toFun := fun f k => f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
        invFun := fun f i j => f (finProdFinEquiv (i, j))
        left_inv := fun f => funext fun i => funext fun j => by simp
        right_inv := fun f => funext fun k => by
          simp only [Prod.mk.eta, Equiv.apply_symm_apply]
        map_add' := fun _ _ => rfl }
  let eB : B ≃+ B_n :=
    eB_fun.trans
      { toFun := fun f k => f (finCongr (mul_comm b_ext r).symm k)
        invFun := fun f k => f (finCongr (mul_comm b_ext r) k)
        left_inv := fun f => funext fun k => by simp
        right_inv := fun f => funext fun k => by simp
        map_add' := fun _ _ => rfl }
  have heB_smul : ∀ (k₀ : K₀) (w : B), eB ((k₀ : K) • w) = eK₀ k₀ • eB w := fun k₀ w => by
    ext k
    have hk_mul : ∀ (j : Fin b_ext) (i : Fin r), eK_n ((k₀ : K) * w j) i = eK₀ k₀ * eK_n (w j) i :=
      fun j i => congrFun (heK_n_smul k₀ (w j)) i
    exact hk_mul _ _
  let ι_mid : TensorProduct K A B ≃+ TensorProduct K_n A_n B_n :=
    (TensorProduct.congr bA.equivFun (LinearEquiv.refl K B)).toAddEquiv.trans
      (((TensorProduct.comm K (Fin d → K) B).trans (tensorFinEquiv K B d)).toAddEquiv.trans
        ((AddEquiv.piCongrRight fun _ => eB).trans
          ((tensorFinEquiv K_n B_n d).symm.trans (TensorProduct.comm K_n B_n A_n)).toAddEquiv))
  let ι' : (Fin m → ZMod p) ≃+ TensorProduct K_n A_n B_n := ι.trans ι_mid
  have hmid_V0 : ∀ (v : V₀) (w : B),
      ι_mid (v.1 ⊗ₜ[K] w) = (fun i => eK₀ (bV₀.repr v i)) ⊗ₜ[K_n] (eB w) := fun v w => by
    have hv_eq : bA.equivFun v.1 = fun i => ((bV₀.repr v i : K₀) : K) := by
      have hv_val : ((∑ i : Fin d, bV₀.repr v i • bV₀ i : V₀) : A) = v.1 :=
        congrArg Subtype.val (bV₀.sum_repr v)
      have hv_sum : v.1 = ∑ i : Fin d, ((bV₀.repr v i : K₀) : K) • bA i := by
        rw [← hv_val, Submodule.coe_sum]
        simp only [hcoe, hbA_apply]
      ext i
      nth_rw 1 [hv_sum]
      simp [bA.equivFun_apply, bA.repr_self, Finsupp.single_apply]
    change ((TensorProduct.comm K_n B_n A_n) ((tensorFinEquiv K_n B_n d).symm
      (fun i => eB ((bA.equivFun v.1 i) • w)))) = _
    rw [hv_eq]
    have hfun : (fun i => eB (((bV₀.repr v i : K₀) : K) • w)) =
        (tensorFinEquiv K_n B_n d) ((eB w) ⊗ₜ[K_n] (fun i => eK₀ (bV₀.repr v i))) := by
      funext i
      exact heB_smul (bV₀.repr v i) w
    rw [hfun, (tensorFinEquiv K_n B_n d).symm_apply_apply]
    rfl
  refine ⟨instA, instB, ι', isTensorSemilinear_of_add_split ?_ ?_⟩
  · rintro _ ⟨g₀, hg₀, rfl⟩ x y
    let g_ext : G₀.map (permCongrHom ι.toEquiv).toMonoidHom :=
      ⟨permCongrHom ι.toEquiv g₀, Subgroup.mem_map.2 ⟨g₀, hg₀, rfl⟩⟩
    obtain ⟨_, hadd, _⟩ := ht.le_gammaL g_ext.2
    change ι_mid (ι (g₀ (ι.symm (ι_mid.symm (x + y))))) =
      ι_mid (ι (g₀ (ι.symm (ι_mid.symm x)))) + ι_mid (ι (g₀ (ι.symm (ι_mid.symm y))))
    rw [ι_mid.symm.map_add]
    exact (congrArg ι_mid (hadd (ι_mid.symm x) (ι_mid.symm y))).trans (ι_mid.map_add _ _)
  · intro g' hg'
    obtain ⟨g₀, hg₀, rfl⟩ := Subgroup.mem_map.1 hg'
    let g_ext : G₀.map (permCongrHom ι.toEquiv).toMonoidHom :=
      ⟨permCongrHom ι.toEquiv g₀, Subgroup.mem_map.2 ⟨g₀, hg₀, rfl⟩⟩
    obtain ⟨σ, gA, gB, haA, hsA, haB, hsB, heq_ext⟩ := ht.split g_ext.1 g_ext.2
    have hgA_gam : gA ∈ GammaL K A := ⟨σ, haA, hsA⟩
    have hgB_gam : gB ∈ GammaL K B := ⟨σ, haB, hsB⟩
    have hgA_GA : gA ∈ G_A := by
      have hproj : (πA g_ext : Perm (ℙ K A)) = projPerm ⟨gA, hgA_gam⟩ :=
        (hcompat g_ext σ gA gB hgA_gam hgB_gam heq_ext).1
      exact Subgroup.mem_map.2 ⟨⟨gA, hgA_gam⟩, Subgroup.mem_map.2
        ⟨πA g_ext, MonoidHom.mem_range.2 ⟨g_ext, rfl⟩, hproj⟩, rfl⟩
    obtain ⟨c, hc⟩ := hV₀_stab gA hgA_GA
    let σ₀ : K₀ ≃+* K₀ :=
      { toFun := fun x => ⟨σ x.1, hσ_pres σ x.1 x.2⟩
        invFun := fun x => ⟨σ.symm x.1, hσ_pres σ.symm x.1 x.2⟩
        left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
        right_inv := fun x => Subtype.ext (σ.apply_symm_apply x.1)
        map_mul' := fun x y => Subtype.ext (σ.map_mul x.1 y.1)
        map_add' := fun x y => Subtype.ext (σ.map_add x.1 y.1) }
    let σ_n : K_n ≃+* K_n := (eK₀.symm.trans σ₀).trans eK₀
    have hgi : ∀ z : A, gA (gA⁻¹ z) = z := fun z => gA.apply_symm_apply z
    have hV0_fwd : ∀ v : V₀, (c⁻¹ : Kˣ).1 • gA v.1 ∈ V₀ := fun v => by
      have hmem : gA v.1 ∈ (fun w => (c : K) • w) '' (V₀ : Set A) := hc ▸ ⟨v.1, v.2, rfl⟩
      obtain ⟨w, hw, hweq⟩ := hmem
      rw [← hweq, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      exact hw
    have hV0_bwd : ∀ v : V₀, gA⁻¹ ((c : K) • v.1) ∈ V₀ := fun v => by
      have hmem : (c : K) • v.1 ∈ gA '' (V₀ : Set A) := hc ▸ ⟨v.1, v.2, rfl⟩
      obtain ⟨w, hw, hweq⟩ := hmem
      change gA.symm ((c : K) • v.1) ∈ V₀
      rw [← hweq, gA.symm_apply_apply]
      exact hw
    let fwdV0 : V₀ → V₀ := fun v => ⟨(c⁻¹ : Kˣ).1 • gA v.1, hV0_fwd v⟩
    let bwdV0 : V₀ → V₀ := fun v => ⟨gA⁻¹ ((c : K) • v.1), hV0_bwd v⟩
    let gV0 : Perm V₀ :=
      { toFun := fwdV0
        invFun := bwdV0
        left_inv := fun v => Subtype.ext (by
          change gA⁻¹ ((c : K) • ((c⁻¹ : Kˣ).1 • gA v.1)) = v.1
          rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
          change (gA⁻¹ * gA) v.1 = v.1
          rw [inv_mul_cancel, Perm.one_apply])
        right_inv := fun v => Subtype.ext (by
          change (c⁻¹ : Kˣ).1 • gA (gA⁻¹ ((c : K) • v.1)) = v.1
          rw [hgi, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]) }
    let eV0 : V₀ ≃+ A_n :=
      bV₀.equivFun.toAddEquiv.trans (AddEquiv.piCongrRight fun _ => eK₀.toAddEquiv)
    have heV0_smul : ∀ (k₀ : K₀) (v : V₀), eV0 (k₀ • v) = eK₀ k₀ • eV0 v := fun k₀ v => by
      ext i
      change eK₀ (bV₀.equivFun (k₀ • v) i) = eK₀ k₀ * eK₀ (bV₀.equivFun v i)
      rw [bV₀.equivFun.map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
    let gA_n : Perm A_n := (permCongrHom eV0.toEquiv) gV0
    have hgA_n_add : ∀ x y : A_n, gA_n (x + y) = gA_n x + gA_n y := fun x y => by
      change eV0 (gV0 (eV0.symm (x + y))) = _
      have hga : ∀ u v : V₀, gV0 (u + v) = gV0 u + gV0 v := fun u v => Subtype.ext (by
        change (c⁻¹ : Kˣ).1 • gA (u.1 + v.1) = (c⁻¹ : Kˣ).1 • gA u.1 + (c⁻¹ : Kˣ).1 • gA v.1
        rw [haA, smul_add])
      rw [eV0.symm.map_add, hga, eV0.map_add]; rfl
    have hgA_n_smul : ∀ (a : K_n) (x : A_n), gA_n (a • x) = σ_n a • gA_n x := fun a x => by
      have he_sm : eV0.symm (a • x) = eK₀.symm a • eV0.symm x := by
        apply eV0.injective
        rw [eV0.apply_symm_apply, heV0_smul, eK₀.apply_symm_apply, eV0.apply_symm_apply]
      have hgs : ∀ (k₀ : K₀) (v : V₀), gV0 (k₀ • v) = σ₀ k₀ • gV0 v := fun k₀ v => Subtype.ext (by
        change (c⁻¹ : Kˣ).1 • gA ((k₀ : K) • v.1) = (σ₀ k₀ : K) • ((c⁻¹ : Kˣ).1 • gA v.1)
        rw [hsA, smul_comm (c⁻¹ : Kˣ).1 (σ k₀.1)]; rfl)
      change eV0 (gV0 (eV0.symm (a • x))) = _
      rw [he_sm, hgs, heV0_smul]
      rfl
    let gB_c : Perm B :=
      { toFun := fun w => (c : K) • gB w
        invFun := fun w => gB⁻¹ ((c⁻¹ : Kˣ).1 • w)
        left_inv := fun w => by
          change gB⁻¹ ((c⁻¹ : Kˣ).1 • ((c : K) • gB w)) = w
          rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
          change (gB⁻¹ * gB) w = w
          rw [inv_mul_cancel, Perm.one_apply]
        right_inv := fun w => by
          change (c : K) • gB (gB⁻¹ ((c⁻¹ : Kˣ).1 • w)) = w
          have hgb_inv : gB (gB⁻¹ ((c⁻¹ : Kˣ).1 • w)) = (c⁻¹ : Kˣ).1 • w := by
            change (gB * gB⁻¹) ((c⁻¹ : Kˣ).1 • w) = _
            rw [mul_inv_cancel, Perm.one_apply]
          rw [hgb_inv, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul] }
    let gB_n : Perm B_n := (permCongrHom eB.toEquiv) gB_c
    have hgB_n_add : ∀ x y : B_n, gB_n (x + y) = gB_n x + gB_n y := fun x y => by
      change eB ((c : K) • gB (eB.symm (x + y))) = _
      rw [eB.symm.map_add, haB, smul_add, eB.map_add]; rfl
    have hgB_n_smul : ∀ (a : K_n) (x : B_n), gB_n (a • x) = σ_n a • gB_n x := fun a x => by
      have he_sm : eB.symm (a • x) = (eK₀.symm a : K) • eB.symm x := by
        apply eB.injective
        rw [eB.apply_symm_apply, heB_smul, eK₀.apply_symm_apply, eB.apply_symm_apply]
      change eB ((c : K) • gB (eB.symm (a • x))) = _
      rw [he_sm, hsB, smul_comm (c : K) (σ (eK₀.symm a : K))]
      have hσe : (σ (eK₀.symm a : K)) = ((σ₀ (eK₀.symm a) : K₀) : K) := rfl
      rw [hσe, heB_smul]
      rfl
    refine ⟨σ_n, gA_n, gB_n, hgA_n_add, hgA_n_smul, hgB_n_add, hgB_n_smul, fun u' w' => ?_⟩
    obtain ⟨v, rfl⟩ := eV0.surjective u'
    obtain ⟨w, rfl⟩ := eB.surjective w'
    have hpre : ι_mid (v.1 ⊗ₜ[K] w) = (eV0 v) ⊗ₜ[K_n] (eB w) := hmid_V0 v w
    have hstep1 : (permCongrHom ι'.toEquiv).toMonoidHom g₀ ((eV0 v) ⊗ₜ[K_n] (eB w)) =
        ι_mid (g_ext.1 (v.1 ⊗ₜ[K] w)) := by
      change ι_mid (ι (g₀ (ι.symm (ι_mid.symm ((eV0 v) ⊗ₜ[K_n] (eB w)))))) =
        ι_mid (ι (g₀ (ι.symm (v.1 ⊗ₜ[K] w))))
      rw [← hpre, ι_mid.symm_apply_apply]
    rw [hstep1, heq_ext]
    have hgv_eq : gA v.1 = (c : K) • (gV0 v).1 := by
      change gA v.1 = (c : K) • ((c⁻¹ : Kˣ).1 • gA v.1)
      rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
    rw [hgv_eq, TensorProduct.smul_tmul, hmid_V0 (gV0 v) ((c : K) • gB w)]
    have hgA_eq : gA_n (eV0 v) = eV0 (gV0 v) := by
      change eV0 (gV0 (eV0.symm (eV0 v))) = _
      rw [eV0.symm_apply_apply]
    have hgB_eq : gB_n (eB w) = eB ((c : K) • gB w) := by
      change eB ((c : K) • gB (eB.symm (eB w))) = _
      rw [eB.symm_apply_apply]
    rw [hgA_eq, hgB_eq]
    rfl

private lemma c5_fha_step {p m f d b_ext : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd8 : 8 ≤ d)
    (hb : 1 ≤ b_ext) (hbd : b_ext ≤ d) (hmd : f * (d * b_ext) = m)
    [Nontrivial (Fin d → GaloisField p f)] [Nontrivial (Fin b_ext → GaloisField p f)]
    {G₀ : Subgroup (Perm (Fin m → ZMod p))}
    (ι : (Fin m → ZMod p) ≃+
      TensorProduct (GaloisField p f) (Fin d → GaloisField p f) (Fin b_ext → GaloisField p f))
    (ht : IsTensorSemilinear (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (πA : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p f) (Fin d → GaloisField p f))
    (πB : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p f) (Fin b_ext → GaloisField p f))
    (hcompat : ∀ (g : G₀.map (permCongrHom ι.toEquiv).toMonoidHom)
      (σ : GaloisField p f ≃+* GaloisField p f)
      (gA : Perm (Fin d → GaloisField p f)) (gB : Perm (Fin b_ext → GaloisField p f))
      (hgA : gA ∈ GammaL (GaloisField p f) (Fin d → GaloisField p f))
      (hgB : gB ∈ GammaL (GaloisField p f) (Fin b_ext → GaloisField p f)),
      (∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField p f] w) = (gA u) ⊗ₜ[GaloisField p f] (gB w)) →
      (πA g : Perm (ℙ (GaloisField p f) (Fin d → GaloisField p f))) = projPerm ⟨gA, hgA⟩ ∧
      (πB g : Perm (ℙ (GaloisField p f) (Fin b_ext → GaloisField p f))) = projPerm ⟨gB, hgB⟩)
    (hBig : (p ^ f) ^ (8 * d * b_ext) < Nat.card (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (hC5 : IsAschbacherC5 (K := GaloisField p f)
      (((πA.range.map (PGammaL _ _).subtype).comap
        (projHom (GaloisField p f) (Fin d → GaloisField p f))).map (GammaL _ _).subtype))
    (ih_f : ∀ f' < f, 1 ≤ f' → ∀ b' : ℕ, 1 ≤ b' → b' ≤ d →
      f' * (d * b') = m →
      ∀ [Nontrivial (Fin d → GaloisField p f')] [Nontrivial (Fin b' → GaloisField p f')]
        (ι' : (Fin m → ZMod p) ≃+
          TensorProduct (GaloisField p f') (Fin d → GaloisField p f') (Fin b' → GaloisField p f')),
        IsTensorSemilinear (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) →
        (p ^ f') ^ (8 * d * b') < Nat.card (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) →
        IsLinearlyImprimitive (K := ZMod p) G₀ ∨ IsInF3 G₀) :
    IsLinearlyImprimitive (K := ZMod p) G₀ ∨ IsInF3 G₀ := by
  classical
  let K := GaloisField p f
  let A := Fin d → K
  let B := Fin b_ext → K
  let _ : Fintype K := Fintype.ofFinite K
  let H_A := πA.range.map (PGammaL K A).subtype
  let G_A := (H_A.comap (projHom K A)).map (GammaL K A).subtype
  obtain ⟨K₀, V₀, hK₀_top, hV₀_span, hV₀_dim, hV₀_stab⟩ := hC5
  obtain ⟨f₀, hf₀_ge, hf₀_dvd, hf₀_impl, hK₀_card, ⟨eK₀⟩⟩ := subfield_card_galoisField hf K₀
  have hf₀_lt : f₀ < f := hf₀_impl hK₀_top
  let r := f / f₀
  have hfr : f₀ * r = f := Nat.mul_div_cancel' hf₀_dvd
  have hr2 : 2 ≤ r := by
    by_contra h1
    have : r ≤ 1 := by omega
    nlinarith
  have hσ_pres : ∀ (σ : K ≃+* K) (x : K), x ∈ K₀ → σ x ∈ K₀ :=
    subfield_mem_aut_invariant hf hf₀_ge K₀ hK₀_card
  by_cases hbd' : r * b_ext ≤ d
  · obtain ⟨instA, instB, ι', ht'⟩ := c5_pos_lift hf (by omega) hb hf₀_ge hr2 hfr K₀ V₀ hV₀_span
      (hV₀_dim.trans (Module.finrank_fin_fun K)) hK₀_card eK₀ hσ_pres ι ht πA πB hcompat hV₀_stab
    let _ := instA
    let _ := instB
    have hBig' : (p ^ f₀) ^ (8 * d * (r * b_ext)) < Nat.card (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) := by
      have hcard_eq : Nat.card (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) =
          Nat.card (G₀.map (permCongrHom ι.toEquiv).toMonoidHom) := by
        rw [Subgroup.card_map_of_injective (permCongrHom ι'.toEquiv).injective,
          Subgroup.card_map_of_injective (permCongrHom ι.toEquiv).injective]
      have hpow_eq : (p ^ f₀) ^ (8 * d * (r * b_ext)) = (p ^ f) ^ (8 * d * b_ext) := by
        rw [← pow_mul, ← pow_mul]
        congr 1
        calc f₀ * (8 * d * (r * b_ext)) = (f₀ * r) * (8 * d * b_ext) := by ring
          _ = f * (8 * d * b_ext) := by rw [hfr]
      rw [hcard_eq, hpow_eq]; exact hBig
    have hmd' : f₀ * (d * (r * b_ext)) = m := by
      calc f₀ * (d * (r * b_ext)) = (f₀ * r) * (d * b_ext) := by ring
        _ = f * (d * b_ext) := by rw [hfr]
        _ = m := hmd
    exact ih_f f₀ hf₀_lt hf₀_ge (r * b_ext) (Nat.mul_pos (by omega) hb) hbd' hmd' ι' ht' hBig'
  · have hGA_gam : G_A ≤ GammaL K A := by
      rintro g ⟨y, -, rfl⟩; exact y.2
    have hGA_lt : Nat.card G_A < (p ^ f₀) ^ (2 * r + d * d + 1) :=
      c5_neg_card_bound hf (by omega) hf₀_ge hfr K₀ V₀ hV₀_span
        (hV₀_dim.trans (Module.finrank_fin_fun K)) hK₀_card eK₀ hσ_pres hGA_gam hV₀_stab
    have hcard_ext : Nat.card (G₀.map (permCongrHom ι.toEquiv).toMonoidHom) ≤
        Nat.card G_A * Nat.card (PGammaL K B) :=
      isTensor_card_le (K := K) (A := A) (B := B) (by rw [Module.finrank_fin_fun]; omega)
        ht πA πB hcompat
    have hPG_le : Nat.card (PGammaL K B) ≤ (p ^ f) ^ (b_ext * b_ext) := by
      by_cases hb1 : b_ext = 1
      · subst hb1
        rw [card_PGammaL_finOne]
        exact Nat.one_le_pow _ _ (pow_pos (Fact.out : p.Prime).pos f)
      · exact (card_PGammaL_lt_pow (p := p) (f := f) (d := b_ext) hf (by omega)).le
    have hq0pos : 0 < p ^ f₀ := pow_pos (Fact.out : p.Prime).pos f₀
    have hexp : 2 * r + d * d + 1 + r * (b_ext * b_ext) ≤ 8 * d * b_ext * r := by
      have hd_lt : d + 1 ≤ r * b_ext := by omega
      have hdb : 1 ≤ d * b_ext := Nat.mul_pos (by omega) hb
      have hrdb : 1 ≤ r * (d * b_ext) := Nat.mul_pos (by omega) hdb
      have h1 : d * d ≤ d * (r * b_ext) := Nat.mul_le_mul_left d (by omega)
      have h1' : d * (r * b_ext) = r * (d * b_ext) := by ring
      have h2 : b_ext * b_ext ≤ d * b_ext := Nat.mul_le_mul_right b_ext hbd
      have h3 : r * (b_ext * b_ext) ≤ r * (d * b_ext) := Nat.mul_le_mul_left r h2
      have h4 : r ≤ r * (d * b_ext) := Nat.le_mul_of_pos_right r hdb
      calc 2 * r + d * d + 1 + r * (b_ext * b_ext)
          ≤ 2 * (r * (d * b_ext)) + r * (d * b_ext) + r * (d * b_ext) + r * (d * b_ext) :=
            Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h4)
              (h1.trans_eq h1')) hrdb) h3
        _ = 5 * (d * b_ext * r) := by ring
        _ ≤ 8 * d * b_ext * r :=
            (Nat.mul_le_mul_right (d * b_ext * r) (by omega : 5 ≤ 8)).trans_eq (by ring)
    have hbound : Nat.card (G₀.map (permCongrHom ι.toEquiv).toMonoidHom) < (p ^ f) ^ (8 * d * b_ext) := by
      have hpow_f : p ^ f = (p ^ f₀) ^ r := by rw [← hfr, pow_mul]
      have hpow_b : ((p ^ f₀) ^ r) ^ (b_ext * b_ext) = (p ^ f₀) ^ (r * (b_ext * b_ext)) := by
        rw [← pow_mul]
      calc Nat.card (G₀.map (permCongrHom ι.toEquiv).toMonoidHom)
          ≤ Nat.card G_A * Nat.card (PGammaL K B) := hcard_ext
        _ ≤ Nat.card G_A * (p ^ f) ^ (b_ext * b_ext) := Nat.mul_le_mul_left _ hPG_le
        _ < (p ^ f₀) ^ (2 * r + d * d + 1) * (p ^ f) ^ (b_ext * b_ext) :=
            Nat.mul_lt_mul_of_pos_right hGA_lt (pow_pos (pow_pos (Fact.out : p.Prime).pos f) _)
        _ = (p ^ f₀) ^ (2 * r + d * d + 1 + r * (b_ext * b_ext)) := by
            rw [hpow_f, hpow_b, ← pow_add]
        _ ≤ (p ^ f₀) ^ (8 * d * b_ext * r) := Nat.pow_le_pow_right hq0pos hexp
        _ = (p ^ f) ^ (8 * d * b_ext) := by
            have hpow_end : (p ^ f) ^ (8 * d * b_ext) = (p ^ f₀) ^ (r * (8 * d * b_ext)) := by
              rw [hpow_f, ← pow_mul]
            rw [hpow_end]
            congr 1
            ring
    exact absurd hBig (not_lt_of_gt hbound)

private lemma commutator_GLV_mem_SLV {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {a b : Perm V} (ha : a ∈ GLV K V) (hb : b ∈ GLV K V) :
    ⁅a, b⁆ ∈ SLV K V := by
  obtain ⟨La, hLa⟩ := ha
  obtain ⟨Lb, hLb⟩ := hb
  have ha_eq : a = La.toEquiv := hLa.symm
  have hb_eq : b = Lb.toEquiv := hLb.symm
  let Lc : V ≃ₗ[K] V := Lb.symm.trans (La.symm.trans (Lb.trans La))
  refine ⟨Lc, ?_, ?_⟩
  · rw [SetLike.mem_coe, MonoidHom.mem_ker]
    have hdet : LinearEquiv.det Lc =
        (LinearEquiv.det La * (LinearEquiv.det La)⁻¹) *
        (LinearEquiv.det Lb * (LinearEquiv.det Lb)⁻¹) := by
      simp only [Lc, LinearEquiv.det_trans, LinearEquiv.det_symm, map_inv]
      ac_rfl
    rw [hdet, mul_inv_cancel, mul_inv_cancel, one_mul]
  · ext x
    change La (Lb (La.symm (Lb.symm x))) = (a * b * a⁻¹ * b⁻¹) x
    simp only [Perm.mul_apply, ha_eq, hb_eq]
    rfl

private lemma Sp_le_SLV_fin {K : Type*} [Field K] {d : ℕ} (hd : 6 ≤ d)
    (B : LinearMap.BilinForm K (Fin d → K)) (hBa : B.IsAlt) (hBn : B.Nondegenerate) :
    Sp K (Fin d → K) B ≤ SLV K (Fin d → K) := by
  rw [← commutator_Sp_eq_self (by rw [Module.finrank_fin_fun]; exact hd) B hBa hBn,
    Subgroup.commutator_le]
  intro a ha b hb
  exact commutator_GLV_mem_SLV (Sp_le_GLV K _ B ha) (Sp_le_GLV K _ B hb)

private lemma handle_non_c8 (hPrimLit : PrimitiveLiterature)
    {p m f d b_ext : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd8 : 8 ≤ d)
    (hb : 1 ≤ b_ext) (hbd : b_ext ≤ d) (hmd : f * (d * b_ext) = m)
    [Nontrivial (Fin d → GaloisField p f)] [Nontrivial (Fin b_ext → GaloisField p f)]
    {G₀ : Subgroup (Perm (Fin m → ZMod p))}
    (hIrr : ∀ W : Submodule (ZMod p) (Fin m → ZMod p),
      (∀ g ∈ G₀, g '' (W : Set _) = (W : Set _)) → W = ⊥ ∨ W = ⊤)
    (ι : (Fin m → ZMod p) ≃+
      TensorProduct (GaloisField p f) (Fin d → GaloisField p f) (Fin b_ext → GaloisField p f))
    (ht : IsTensorSemilinear (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (πA : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p f) (Fin d → GaloisField p f))
    (πB : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p f) (Fin b_ext → GaloisField p f))
    (hcompat : ∀ (g : G₀.map (permCongrHom ι.toEquiv).toMonoidHom)
      (σ : GaloisField p f ≃+* GaloisField p f)
      (gA : Perm (Fin d → GaloisField p f)) (gB : Perm (Fin b_ext → GaloisField p f))
      (hgA : gA ∈ GammaL (GaloisField p f) (Fin d → GaloisField p f))
      (hgB : gB ∈ GammaL (GaloisField p f) (Fin b_ext → GaloisField p f)),
      (∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField p f] w) = (gA u) ⊗ₜ[GaloisField p f] (gB w)) →
      (πA g : Perm (ℙ (GaloisField p f) (Fin d → GaloisField p f))) = projPerm ⟨gA, hgA⟩ ∧
      (πB g : Perm (ℙ (GaloisField p f) (Fin b_ext → GaloisField p f))) = projPerm ⟨gB, hgB⟩)
    (hBig : (p ^ f) ^ (8 * d * b_ext) < Nat.card (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (hGA_big : (p ^ f) ^ (7 * d) < Nat.card (((πA.range.map (PGammaL _ _).subtype).comap
      (projHom (GaloisField p f) (Fin d → GaloisField p f))).map (GammaL _ _).subtype))
    (ih_d : ∀ d' < d, 1 ≤ d' → ∀ f' b' : ℕ, 1 ≤ f' → 1 ≤ b' → b' ≤ d' →
      f' * (d' * b') = m →
      ∀ [Nontrivial (Fin d' → GaloisField p f')] [Nontrivial (Fin b' → GaloisField p f')]
        (ι' : (Fin m → ZMod p) ≃+
          TensorProduct (GaloisField p f') (Fin d' → GaloisField p f') (Fin b' → GaloisField p f')),
        IsTensorSemilinear (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) →
        (p ^ f') ^ (8 * d' * b') < Nat.card (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) →
        IsLinearlyImprimitive (K := ZMod p) G₀ ∨ IsInF3 G₀)
    (ih_f : ∀ f' < f, 1 ≤ f' → ∀ b' : ℕ, 1 ≤ b' → b' ≤ d →
      f' * (d * b') = m →
      ∀ [Nontrivial (Fin d → GaloisField p f')] [Nontrivial (Fin b' → GaloisField p f')]
        (ι' : (Fin m → ZMod p) ≃+
          TensorProduct (GaloisField p f') (Fin d → GaloisField p f') (Fin b' → GaloisField p f')),
        IsTensorSemilinear (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) →
        (p ^ f') ^ (8 * d * b') < Nat.card (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) →
        IsLinearlyImprimitive (K := ZMod p) G₀ ∨ IsInF3 G₀)
    (hDisj :
      let K := GaloisField p f
      let A := Fin d → K
      let G_A := (((πA.range.map (PGammaL K A).subtype).comap
        (projHom K A)).map (GammaL K A).subtype)
      IsAschbacherC1 (K := K) G_A ∨ IsAschbacherC2 (K := K) G_A ∨
      IsAschbacherC3GL (K := K) G_A ∨ IsAschbacherC4 (K := K) G_A ∨
      IsAschbacherC5 (K := K) G_A ∨ IsAschbacherC6 p (K := K) d G_A ∨
      IsAschbacherC7 (K := K) d G_A ∨
      (∃ M : Subgroup (Perm A), G_A ≤ M ∧ IsAschbacherClassS p f d M)) :
    IsLinearlyImprimitive (K := ZMod p) G₀ ∨ IsInF3 G₀ := by
  let K := GaloisField p f
  let A := Fin d → K
  let H_A := πA.range.map (PGammaL K A).subtype
  let G_A := (H_A.comap (projHom K A)).map (GammaL K A).subtype
  have hGA_gam : G_A ≤ GammaL K A := by
    rintro g ⟨y, -, rfl⟩; exact y.2
  rcases hDisj with hC1 | hC2 | hC3 | hC4 | hC5 | hC6 | hC7 | ⟨M, hGAM, hClassS⟩
  · exact False.elim (c1_of_G_A_contradicts hIrr ι ht πA
      (fun g σ gA gB hgA hgB heq => (hcompat g σ gA gB hgA hgB heq).1)
      (by rw [Module.finrank_fin_fun]; omega) hC1)
  · exact Or.inl (c2_of_G_A_imprimitive ι ht πA
      (fun g σ gA gB hgA hgB heq => (hcompat g σ gA gB hgA hgB heq).1) hC2)
  · exact c3_fha_step hf hd8 hb hbd hmd ι ht πA πB hcompat hBig hC3 ih_d
  · exact c4_fha_step hf hd8 hb hbd hmd ι ht πA πB hcompat hBig hC4 ih_d
  · exact c5_fha_step hf hd8 hb hbd hmd ι ht πA πB hcompat hBig hC5 ih_f
  · exact False.elim (c6_fha_contradicts hf hd8 hGA_gam hC6 hGA_big)
  · exact False.elim (c7_fha_contradicts hf hd8 hGA_gam hC7 hGA_big)
  · exact deletedPerm_sub_alt_or_red hPrimLit hf hd8 hb hbd hmd hIrr ι ht πA πB
      hcompat hBig hGA_big hGAM hClassS

private lemma c8_o_step (hPrimLit : PrimitiveLiterature)
    {p m f d b_ext : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd8 : 8 ≤ d)
    (hb : 1 ≤ b_ext) (hbd : b_ext ≤ d) (hmd : f * (d * b_ext) = m)
    [Nontrivial (Fin d → GaloisField p f)] [Nontrivial (Fin b_ext → GaloisField p f)]
    {G₀ : Subgroup (Perm (Fin m → ZMod p))}
    (hIrr : ∀ W : Submodule (ZMod p) (Fin m → ZMod p),
      (∀ g ∈ G₀, g '' (W : Set _) = (W : Set _)) → W = ⊥ ∨ W = ⊤)
    (ι : (Fin m → ZMod p) ≃+
      TensorProduct (GaloisField p f) (Fin d → GaloisField p f) (Fin b_ext → GaloisField p f))
    (ht : IsTensorSemilinear (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (πA : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p f) (Fin d → GaloisField p f))
    (πB : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p f) (Fin b_ext → GaloisField p f))
    (hcompat : ∀ (g : G₀.map (permCongrHom ι.toEquiv).toMonoidHom)
      (σ : GaloisField p f ≃+* GaloisField p f)
      (gA : Perm (Fin d → GaloisField p f)) (gB : Perm (Fin b_ext → GaloisField p f))
      (hgA : gA ∈ GammaL (GaloisField p f) (Fin d → GaloisField p f))
      (hgB : gB ∈ GammaL (GaloisField p f) (Fin b_ext → GaloisField p f)),
      (∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField p f] w) = (gA u) ⊗ₜ[GaloisField p f] (gB w)) →
      (πA g : Perm (ℙ (GaloisField p f) (Fin d → GaloisField p f))) = projPerm ⟨gA, hgA⟩ ∧
      (πB g : Perm (ℙ (GaloisField p f) (Fin b_ext → GaloisField p f))) = projPerm ⟨gB, hgB⟩)
    (hBig : (p ^ f) ^ (8 * d * b_ext) < Nat.card (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (hGA_big : (p ^ f) ^ (7 * d) < Nat.card (((πA.range.map (PGammaL _ _).subtype).comap
      (projHom (GaloisField p f) (Fin d → GaloisField p f))).map (GammaL _ _).subtype))
    (ih_d : ∀ d' < d, 1 ≤ d' → ∀ f' b' : ℕ, 1 ≤ f' → 1 ≤ b' → b' ≤ d' →
      f' * (d' * b') = m →
      ∀ [Nontrivial (Fin d' → GaloisField p f')] [Nontrivial (Fin b' → GaloisField p f')]
        (ι' : (Fin m → ZMod p) ≃+
          TensorProduct (GaloisField p f') (Fin d' → GaloisField p f') (Fin b' → GaloisField p f')),
        IsTensorSemilinear (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) →
        (p ^ f') ^ (8 * d' * b') < Nat.card (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) →
        IsLinearlyImprimitive (K := ZMod p) G₀ ∨ IsInF3 G₀)
    (ih_f : ∀ f' < f, 1 ≤ f' → ∀ b' : ℕ, 1 ≤ b' → b' ≤ d →
      f' * (d * b') = m →
      ∀ [Nontrivial (Fin d → GaloisField p f')] [Nontrivial (Fin b' → GaloisField p f')]
        (ι' : (Fin m → ZMod p) ≃+
          TensorProduct (GaloisField p f') (Fin d → GaloisField p f') (Fin b' → GaloisField p f')),
        IsTensorSemilinear (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) →
        (p ^ f') ^ (8 * d * b') < Nat.card (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) →
        IsLinearlyImprimitive (K := ZMod p) G₀ ∨ IsInF3 G₀)
    (Q : QuadraticForm (GaloisField p f) (Fin d → GaloisField p f))
    (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hGA_O : (((πA.range.map (PGammaL _ _).subtype).comap
      (projHom (GaloisField p f) (Fin d → GaloisField p f))).map (GammaL _ _).subtype) ≤
      GammaOV (GaloisField p f) (Fin d → GaloisField p f) Q) :
    IsLinearlyImprimitive (K := ZMod p) G₀ ∨ IsInF3 G₀ := by
  classical
  let K := GaloisField p f
  let A := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  let H_A := πA.range.map (PGammaL K A).subtype
  let G_A := (H_A.comap (projHom K A)).map (GammaL K A).subtype
  have hOm_SOV : OmegaV K A Q ≤ SOV K A Q := by
    rw [OmegaV, Subgroup.commutator_le]
    intro a ha b hb
    rw [commutatorElement_def]
    exact (SOV K A Q).mul_mem ((SOV K A Q).mul_mem ((SOV K A Q).mul_mem ha hb)
      ((SOV K A Q).inv_mem ha)) ((SOV K A Q).inv_mem hb)
  by_cases hOm : OmegaV K A Q ≤ G_A
  · refine Or.inr (lift_X_to_F3 hf (by omega : 3 ≤ d) hb hbd hmd ι ht πA πB hcompat hBig
      hOm ?_ ?_ ?_ ?_ ?_ ?_)
    · exact fun _ hx => (hOm_SOV hx).2
    · refine ⟨fun ⟨x, hxO⟩ hx ⟨g, hg⟩ => ?_⟩
      exact (normal_GammaOV_OmegaV (by omega : 2 ≤ d) Q).conj_mem
        ⟨x, GOV_le_GammaOV Q (hOm_SOV hx).1⟩ hx ⟨g, hGA_O hg⟩
    · exact commutator_OmegaV_eq_self hPrimLit.classicalPolarTrans hf (by omega : 5 ≤ d) Q hQnd
    · have hEq : ((OmegaV K A Q).subgroupOf (GammaL K A)).map (projHom K A) = POmega K A Q := by
        rw [POmega, projImage_eq_map _ ((OmegaV_le_GLV K A Q).trans (GLV_le_GammaL K A))]
      rw [hEq]
      exact (hPrimLit.classicalPolarTrans.2 p f d Q hf (by omega : 5 ≤ d) hQnd).2.2.1
    · have hGA_gam : Nat.card G_A ≤ Nat.card (GammaOV K A Q) :=
        Nat.card_le_card_of_injective (Subgroup.inclusion hGA_O) (Subgroup.inclusion_injective hGA_O)
      have hGov := card_GammaOV_le_mul_OmegaV hPrimLit.classicalPolarTrans hf (by omega : 5 ≤ d) Q hQnd
      have hOm_proj := card_subgroup_GammaL_le_mul_proj (K := K) (V := A)
        (by rw [Module.finrank_fin_fun]; omega) ((OmegaV_le_GLV K A Q).trans (GLV_le_GammaL K A))
      have hKcard : Fintype.card K = p ^ f := by
        rw [Fintype.card_eq_nat_card, GaloisField.card p f (by omega)]
      rw [hKcard] at hOm_proj
      have hq2 : 2 ≤ p ^ f := by
        calc 2 ≤ p := (Fact.out : p.Prime).two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ f := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hf
      have hf_lt : f < p ^ f := by
        have := le_prime_pow_sub_one (Fact.out : p.Prime).two_le hf; omega
      have hqpos : 0 < p ^ f := by omega
      have h4_lt : 4 < (p ^ f) ^ 3 := by
        have : 2 ^ 3 ≤ (p ^ f) ^ 3 := Nat.pow_le_pow_left hq2 3
        omega
      have hcoef : 4 * f * (p ^ f - 1) * (p ^ f - 1) < (p ^ f) ^ 6 := by
        calc 4 * f * (p ^ f - 1) * (p ^ f - 1)
            ≤ 4 * (p ^ f) * (p ^ f) * (p ^ f) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hf_lt.le) (Nat.sub_le _ _))
                (Nat.sub_le _ _)
          _ = 4 * (p ^ f) ^ 3 := by ring
          _ < (p ^ f) ^ 3 * (p ^ f) ^ 3 := Nat.mul_lt_mul_of_pos_right h4_lt (pow_pos hqpos 3)
          _ = (p ^ f) ^ 6 := by ring
      calc Nat.card G_A ≤ Nat.card (GammaOV K A Q) := hGA_gam
        _ ≤ 4 * f * (p ^ f - 1) * Nat.card (OmegaV K A Q) := hGov
        _ ≤ 4 * f * (p ^ f - 1) * ((p ^ f - 1) *
              Nat.card ((OmegaV K A Q |>.subgroupOf (GammaL K A)).map (projHom K A))) :=
            Nat.mul_le_mul_left _ hOm_proj
        _ = (4 * f * (p ^ f - 1) * (p ^ f - 1)) *
              Nat.card ((OmegaV K A Q |>.subgroupOf (GammaL K A)).map (projHom K A)) := by ring
        _ < (p ^ f) ^ 6 * Nat.card ((OmegaV K A Q |>.subgroupOf (GammaL K A)).map (projHom K A)) :=
            Nat.mul_lt_mul_of_pos_right hcoef Nat.card_pos
    · refine Or.inl ⟨LinearEquiv.refl K A, Or.inr (Or.inr (Or.inr ⟨Q, hQnd, ?_⟩))⟩
      have hid : (permCongrHom (LinearEquiv.refl K A).toEquiv).toMonoidHom = MonoidHom.id (Perm A) :=
        MonoidHom.ext fun (g : Perm A) => Equiv.ext fun (x : A) => rfl
      rw [hid, Subgroup.map_id]
  · rcases hPrimLit.aschbacher.2.2.2 p f d Q G_A hf (by omega : 5 ≤ d) hQnd hGA_O hOm with
      hC1 | hC2 | hC3 | hC4 | hC5 | hC6 | hC7 | ⟨M, hGAM, -, hClassS⟩
    · exact handle_non_c8 hPrimLit hf hd8 hb hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f (Or.inl hC1)
    · obtain ⟨l, W, hl, hWne, hdim, hsup, hdisj, -, hperm⟩ := hC2
      exact handle_non_c8 hPrimLit hf hd8 hb hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f (Or.inr (Or.inl ⟨l, W, hl, hWne, hdim, hsup, hdisj, hperm⟩))
    · have hC3GL : IsAschbacherC3GL (K := K) G_A := by
        rcases hC3 with ⟨K', hF', hFin', hAlg', hMod', hST', r, hr, hfr, Q', -, -, hGO⟩ |
            ⟨K', hF', hFin', hAlg', hMod', hST', h2, σ', B', _, _, _, _, hGU⟩
        · let _ := hF'; let _ := hFin'; let _ := hAlg'; let _ := hMod'; let _ := hST'
          exact ⟨K', hF', hFin', hAlg', hMod', hST', r, hr, hfr, hGO.trans (fun _ hg => hg.1)⟩
        · let _ := hF'; let _ := hFin'; let _ := hAlg'; let _ := hMod'; let _ := hST'
          exact ⟨K', hF', hFin', hAlg', hMod', hST', 2, Nat.prime_two, h2, hGU.trans (fun _ hg => hg.1)⟩
      exact handle_non_c8 hPrimLit hf hd8 hb hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f (Or.inr (Or.inr (Or.inl hC3GL)))
    · obtain ⟨A₀, B₀, hF₀, hM₀, hF₀', hM₀', ι₀, ha₀, hb₀, -, hsplit₀⟩ := hC4
      exact handle_non_c8 hPrimLit hf hd8 hb hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f (Or.inr (Or.inr (Or.inr (Or.inl ⟨A₀, B₀, hF₀, hM₀, hF₀', hM₀', ι₀, ha₀, hb₀, hsplit₀⟩))))
    · obtain ⟨K₀, V₀, hK₀, hspan, hdim, -, hstab⟩ := hC5
      exact handle_non_c8 hPrimLit hf hd8 hb hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨K₀, V₀, hK₀, hspan, hdim, hstab⟩)))))
    · exact handle_non_c8 hPrimLit hf hd8 hb hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hC6))))))
    · exact handle_non_c8 hPrimLit hf hd8 hb hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hC7)))))))
    · exact handle_non_c8 hPrimLit hf hd8 hb hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨M, hGAM, hClassS⟩)))))))

private lemma c8_su_step (hPrimLit : PrimitiveLiterature)
    {p m f₀ d b_ext : ℕ} [Fact p.Prime] (hf₀ : 1 ≤ f₀) (hd8 : 8 ≤ d)
    (hb : 1 ≤ b_ext) (hbd : b_ext ≤ d) (hmd : (2 * f₀) * (d * b_ext) = m)
    [Nontrivial (Fin d → GaloisField p (2 * f₀))]
    [Nontrivial (Fin b_ext → GaloisField p (2 * f₀))]
    {G₀ : Subgroup (Perm (Fin m → ZMod p))}
    (hIrr : ∀ W : Submodule (ZMod p) (Fin m → ZMod p),
      (∀ g ∈ G₀, g '' (W : Set _) = (W : Set _)) → W = ⊥ ∨ W = ⊤)
    (ι : (Fin m → ZMod p) ≃+
      TensorProduct (GaloisField p (2 * f₀))
        (Fin d → GaloisField p (2 * f₀)) (Fin b_ext → GaloisField p (2 * f₀)))
    (ht : IsTensorSemilinear (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (πA : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p (2 * f₀)) (Fin d → GaloisField p (2 * f₀)))
    (πB : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p (2 * f₀)) (Fin b_ext → GaloisField p (2 * f₀)))
    (hcompat : ∀ (g : G₀.map (permCongrHom ι.toEquiv).toMonoidHom)
      (σ : GaloisField p (2 * f₀) ≃+* GaloisField p (2 * f₀))
      (gA : Perm (Fin d → GaloisField p (2 * f₀)))
      (gB : Perm (Fin b_ext → GaloisField p (2 * f₀)))
      (hgA : gA ∈ GammaL (GaloisField p (2 * f₀)) (Fin d → GaloisField p (2 * f₀)))
      (hgB : gB ∈ GammaL (GaloisField p (2 * f₀)) (Fin b_ext → GaloisField p (2 * f₀))),
      (∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField p (2 * f₀)] w) =
        (gA u) ⊗ₜ[GaloisField p (2 * f₀)] (gB w)) →
      (πA g : Perm (ℙ (GaloisField p (2 * f₀)) (Fin d → GaloisField p (2 * f₀)))) =
        projPerm ⟨gA, hgA⟩ ∧
      (πB g : Perm (ℙ (GaloisField p (2 * f₀)) (Fin b_ext → GaloisField p (2 * f₀)))) =
        projPerm ⟨gB, hgB⟩)
    (hBig : (p ^ (2 * f₀)) ^ (8 * d * b_ext) <
      Nat.card (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (hGA_big : (p ^ (2 * f₀)) ^ (7 * d) < Nat.card (((πA.range.map (PGammaL _ _).subtype).comap
      (projHom (GaloisField p (2 * f₀)) (Fin d → GaloisField p (2 * f₀)))).map (GammaL _ _).subtype))
    (ih_d : ∀ d' < d, 1 ≤ d' → ∀ f' b' : ℕ, 1 ≤ f' → 1 ≤ b' → b' ≤ d' →
      f' * (d' * b') = m →
      ∀ [Nontrivial (Fin d' → GaloisField p f')] [Nontrivial (Fin b' → GaloisField p f')]
        (ι' : (Fin m → ZMod p) ≃+
          TensorProduct (GaloisField p f') (Fin d' → GaloisField p f') (Fin b' → GaloisField p f')),
        IsTensorSemilinear (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) →
        (p ^ f') ^ (8 * d' * b') < Nat.card (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) →
        IsLinearlyImprimitive (K := ZMod p) G₀ ∨ IsInF3 G₀)
    (ih_f : ∀ f' < 2 * f₀, 1 ≤ f' → ∀ b' : ℕ, 1 ≤ b' → b' ≤ d →
      f' * (d * b') = m →
      ∀ [Nontrivial (Fin d → GaloisField p f')] [Nontrivial (Fin b' → GaloisField p f')]
        (ι' : (Fin m → ZMod p) ≃+
          TensorProduct (GaloisField p f') (Fin d → GaloisField p f') (Fin b' → GaloisField p f')),
        IsTensorSemilinear (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) →
        (p ^ f') ^ (8 * d * b') < Nat.card (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) →
        IsLinearlyImprimitive (K := ZMod p) G₀ ∨ IsInF3 G₀)
    (σ : GaloisField p (2 * f₀) ≃+* GaloisField p (2 * f₀))
    (B_u : (Fin d → GaloisField p (2 * f₀)) → (Fin d → GaloisField p (2 * f₀)) →
      GaloisField p (2 * f₀))
    (hσ_inv : σ.symm = σ) (hσ_ne : σ ≠ RingEquiv.refl _) (hB_u : IsHermitianForm σ B_u)
    (hGA_U : (((πA.range.map (PGammaL _ _).subtype).comap
      (projHom (GaloisField p (2 * f₀)) (Fin d → GaloisField p (2 * f₀)))).map (GammaL _ _).subtype) ≤
      GammaUV (GaloisField p (2 * f₀)) (Fin d → GaloisField p (2 * f₀)) B_u) :
    IsLinearlyImprimitive (K := ZMod p) G₀ ∨ IsInF3 G₀ := by
  classical
  let f := 2 * f₀
  have hf : 1 ≤ f := by omega
  let K := GaloisField p f
  let A := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  let H_A := πA.range.map (PGammaL K A).subtype
  let G_A := (H_A.comap (projHom K A)).map (GammaL K A).subtype
  by_cases hSU : SUV K A B_u ≤ G_A
  · refine Or.inr (lift_X_to_F3 hf (by omega : 3 ≤ d) hb hbd hmd ι ht πA πB hcompat hBig
      hSU ?_ ?_ ?_ ?_ ?_ ?_)
    · exact fun _ hx => hx.2
    · refine ⟨fun ⟨x, hxU⟩ hx ⟨g, hg⟩ => ?_⟩
      exact (normal_GammaUV_SUV (by omega : 2 ≤ d) B_u).conj_mem
        ⟨x, GUV_le_GammaUV B_u hx.1⟩ hx ⟨g, hGA_U hg⟩
    · exact commutator_SUV_eq_self hPrimLit.classicalPolarTrans hf₀ (by omega : 4 ≤ d) hσ_inv hσ_ne B_u hB_u
    · have hSU_gam : SUV K A B_u ≤ GammaL K A :=
        fun _ hx => GLV_le_GammaL K A (SLV_le_GLV K A hx.2)
      have hEq : ((SUV K A B_u).subgroupOf (GammaL K A)).map (projHom K A) = PSU K A B_u := by
        rw [PSU, projImage_eq_map (SUV K A B_u) hSU_gam]
      rw [hEq]
      exact (hPrimLit.classicalPolarTrans.1 p f₀ d σ B_u hf₀ (by omega : 4 ≤ d) hσ_inv hσ_ne hB_u).2.2.1
    · have hGA_gam : Nat.card G_A ≤ Nat.card (GammaUV K A B_u) :=
        Nat.card_le_card_of_injective (Subgroup.inclusion hGA_U) (Subgroup.inclusion_injective hGA_U)
      have hGuv := card_GammaUV_le_mul_SUV (p := p) (f := f) (d := d) hf (by omega) B_u
      have hSU_gam : SUV K A B_u ≤ GammaL K A :=
        fun _ hx => GLV_le_GammaL K A (SLV_le_GLV K A hx.2)
      have hSU_proj := card_subgroup_GammaL_le_mul_proj (K := K) (V := A)
        (by rw [Module.finrank_fin_fun]; omega) hSU_gam
      have hKcard : Fintype.card K = p ^ f := by
        rw [Fintype.card_eq_nat_card, GaloisField.card p f (by omega)]
      rw [hKcard] at hSU_proj
      have hq2 : 2 ≤ p ^ f := by
        calc 2 ≤ p := (Fact.out : p.Prime).two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ f := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hf
      have hf_lt : f < p ^ f := by
        have := le_prime_pow_sub_one (Fact.out : p.Prime).two_le hf; omega
      have hqpos : 0 < p ^ f := by omega
      have hcoef : f * (p ^ f - 1) ^ 2 * (p ^ f - 1) < (p ^ f) ^ 6 := by
        calc f * (p ^ f - 1) ^ 2 * (p ^ f - 1)
            ≤ (p ^ f - 1) * (p ^ f) ^ 2 * (p ^ f) :=
              Nat.mul_le_mul (Nat.mul_le_mul (le_prime_pow_sub_one (Fact.out : p.Prime).two_le hf)
                (Nat.pow_le_pow_left (Nat.sub_le _ _) 2)) (Nat.sub_le _ _)
          _ < (p ^ f) * (p ^ f) ^ 2 * (p ^ f) := by
              have := Nat.mul_lt_mul_of_pos_right (by omega : p ^ f - 1 < p ^ f) (pow_pos hqpos 2)
              exact Nat.mul_lt_mul_of_pos_right this hqpos
          _ = (p ^ f) ^ 4 := by ring
          _ ≤ (p ^ f) ^ 6 := Nat.pow_le_pow_right hqpos (by omega)
      calc Nat.card G_A ≤ Nat.card (GammaUV K A B_u) := hGA_gam
        _ ≤ f * (p ^ f - 1) ^ 2 * Nat.card (SUV K A B_u) := hGuv
        _ ≤ f * (p ^ f - 1) ^ 2 * ((p ^ f - 1) *
              Nat.card ((SUV K A B_u |>.subgroupOf (GammaL K A)).map (projHom K A))) :=
            Nat.mul_le_mul_left _ hSU_proj
        _ = (f * (p ^ f - 1) ^ 2 * (p ^ f - 1)) *
              Nat.card ((SUV K A B_u |>.subgroupOf (GammaL K A)).map (projHom K A)) := by ring
        _ < (p ^ f) ^ 6 * Nat.card ((SUV K A B_u |>.subgroupOf (GammaL K A)).map (projHom K A)) :=
            Nat.mul_lt_mul_of_pos_right hcoef Nat.card_pos
    · refine Or.inl ⟨LinearEquiv.refl K A, Or.inr (Or.inr (Or.inl ⟨f₀, σ, B_u, rfl, hσ_inv, hσ_ne, hB_u, ?_⟩))⟩
      have hid : (permCongrHom (LinearEquiv.refl K A).toEquiv).toMonoidHom = MonoidHom.id (Perm A) :=
        MonoidHom.ext fun (g : Perm A) => Equiv.ext fun (x : A) => rfl
      rw [hid, Subgroup.map_id]
  · rcases hPrimLit.aschbacher.2.2.1 p f₀ d σ B_u G_A hf₀ (by omega : 3 ≤ d)
        hσ_inv hσ_ne hB_u hGA_U hSU with
      hC1 | hC2 | hC3 | hC4 | hC5 | hC6 | hC7 | ⟨M, hGAM, -, hClassS⟩
    · exact handle_non_c8 hPrimLit hf hd8 hb hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f (Or.inl hC1)
    · obtain ⟨l, W, hl, hWne, hdim, hsup, hdisj, -, hperm⟩ := hC2
      exact handle_non_c8 hPrimLit hf hd8 hb hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f (Or.inr (Or.inl ⟨l, W, hl, hWne, hdim, hsup, hdisj, hperm⟩))
    · obtain ⟨K', hF', hFin', hAlg', hMod', hST', r, hr, -, hfr, σ', B', _, _, _, _, _, hGU⟩ := hC3
      let _ := hF'; let _ := hFin'; let _ := hAlg'; let _ := hMod'; let _ := hST'
      exact handle_non_c8 hPrimLit hf hd8 hb hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f (Or.inr (Or.inr (Or.inl ⟨K', hF', hFin', hAlg', hMod', hST', r, hr, hfr, hGU.trans (fun _ hg => hg.1)⟩)))
    · obtain ⟨A₀, B₀, hF₀, hM₀, hF₀', hM₀', ι₀, ha₀, hb₀, -, hsplit₀⟩ := hC4
      exact handle_non_c8 hPrimLit hf hd8 hb hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f (Or.inr (Or.inr (Or.inr (Or.inl ⟨A₀, B₀, hF₀, hM₀, hF₀', hM₀', ι₀, ha₀, hb₀, hsplit₀⟩))))
    · obtain ⟨K₀, V₀, hK₀, hspan, hdim, -, hstab⟩ := hC5
      exact handle_non_c8 hPrimLit hf hd8 hb hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨K₀, V₀, hK₀, hspan, hdim, hstab⟩)))))
    · exact handle_non_c8 hPrimLit hf hd8 hb hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hC6))))))
    · exact handle_non_c8 hPrimLit hf hd8 hb hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hC7)))))))
    · exact handle_non_c8 hPrimLit hf hd8 hb hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨M, hGAM, hClassS⟩)))))))

private lemma c8_sp_step (hPrimLit : PrimitiveLiterature)
    {p m f d b_ext : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd8 : 8 ≤ d)
    (hb : 1 ≤ b_ext) (hbd : b_ext ≤ d) (hmd : f * (d * b_ext) = m)
    [Nontrivial (Fin d → GaloisField p f)] [Nontrivial (Fin b_ext → GaloisField p f)]
    {G₀ : Subgroup (Perm (Fin m → ZMod p))}
    (hIrr : ∀ W : Submodule (ZMod p) (Fin m → ZMod p),
      (∀ g ∈ G₀, g '' (W : Set _) = (W : Set _)) → W = ⊥ ∨ W = ⊤)
    (ι : (Fin m → ZMod p) ≃+
      TensorProduct (GaloisField p f) (Fin d → GaloisField p f) (Fin b_ext → GaloisField p f))
    (ht : IsTensorSemilinear (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (πA : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p f) (Fin d → GaloisField p f))
    (πB : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p f) (Fin b_ext → GaloisField p f))
    (hcompat : ∀ (g : G₀.map (permCongrHom ι.toEquiv).toMonoidHom)
      (σ : GaloisField p f ≃+* GaloisField p f)
      (gA : Perm (Fin d → GaloisField p f)) (gB : Perm (Fin b_ext → GaloisField p f))
      (hgA : gA ∈ GammaL (GaloisField p f) (Fin d → GaloisField p f))
      (hgB : gB ∈ GammaL (GaloisField p f) (Fin b_ext → GaloisField p f)),
      (∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField p f] w) = (gA u) ⊗ₜ[GaloisField p f] (gB w)) →
      (πA g : Perm (ℙ (GaloisField p f) (Fin d → GaloisField p f))) = projPerm ⟨gA, hgA⟩ ∧
      (πB g : Perm (ℙ (GaloisField p f) (Fin b_ext → GaloisField p f))) = projPerm ⟨gB, hgB⟩)
    (hBig : (p ^ f) ^ (8 * d * b_ext) < Nat.card (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (hGA_big : (p ^ f) ^ (7 * d) < Nat.card (((πA.range.map (PGammaL _ _).subtype).comap
      (projHom (GaloisField p f) (Fin d → GaloisField p f))).map (GammaL _ _).subtype))
    (ih_d : ∀ d' < d, 1 ≤ d' → ∀ f' b' : ℕ, 1 ≤ f' → 1 ≤ b' → b' ≤ d' →
      f' * (d' * b') = m →
      ∀ [Nontrivial (Fin d' → GaloisField p f')] [Nontrivial (Fin b' → GaloisField p f')]
        (ι' : (Fin m → ZMod p) ≃+
          TensorProduct (GaloisField p f') (Fin d' → GaloisField p f') (Fin b' → GaloisField p f')),
        IsTensorSemilinear (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) →
        (p ^ f') ^ (8 * d' * b') < Nat.card (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) →
        IsLinearlyImprimitive (K := ZMod p) G₀ ∨ IsInF3 G₀)
    (ih_f : ∀ f' < f, 1 ≤ f' → ∀ b' : ℕ, 1 ≤ b' → b' ≤ d →
      f' * (d * b') = m →
      ∀ [Nontrivial (Fin d → GaloisField p f')] [Nontrivial (Fin b' → GaloisField p f')]
        (ι' : (Fin m → ZMod p) ≃+
          TensorProduct (GaloisField p f') (Fin d → GaloisField p f') (Fin b' → GaloisField p f')),
        IsTensorSemilinear (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) →
        (p ^ f') ^ (8 * d * b') < Nat.card (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) →
        IsLinearlyImprimitive (K := ZMod p) G₀ ∨ IsInF3 G₀)
    (B_alt : LinearMap.BilinForm (GaloisField p f) (Fin d → GaloisField p f))
    (hBa : B_alt.IsAlt) (hBnd : B_alt.Nondegenerate)
    (hGA_Sp : (((πA.range.map (PGammaL _ _).subtype).comap
      (projHom (GaloisField p f) (Fin d → GaloisField p f))).map (GammaL _ _).subtype) ≤
      GammaSp (GaloisField p f) (Fin d → GaloisField p f) B_alt) :
    IsLinearlyImprimitive (K := ZMod p) G₀ ∨ IsInF3 G₀ := by
  classical
  let K := GaloisField p f
  let A := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  let H_A := πA.range.map (PGammaL K A).subtype
  let G_A := (H_A.comap (projHom K A)).map (GammaL K A).subtype
  by_cases hSp : Sp K A B_alt ≤ G_A
  · refine Or.inr (lift_X_to_F3 hf (by omega : 3 ≤ d) hb hbd hmd ι ht πA πB hcompat hBig
      hSp ?_ ?_ ?_ ?_ ?_ ?_)
    · exact Sp_le_SLV_fin (by omega) B_alt hBa hBnd
    · refine ⟨fun ⟨x, hxSp⟩ hx ⟨g, hg⟩ => ?_⟩
      exact (normal_GammaSp_Sp B_alt).conj_mem ⟨x, Sp_le_GammaSp B_alt hx⟩ hx ⟨g, hGA_Sp hg⟩
    · exact commutator_Sp_eq_self (by rw [Module.finrank_fin_fun]; omega) B_alt hBa hBnd
    · have hEq : ((Sp K A B_alt).subgroupOf (GammaL K A)).map (projHom K A) = PSp K A B_alt := by
        rw [PSp, projImage_eq_map _ ((Sp_le_GLV K A B_alt).trans (GLV_le_GammaL K A))]
      rw [hEq]
      exact PSp_isSimpleGroup (by omega : 6 ≤ d) hBa hBnd
    · have hGA_gam : Nat.card G_A ≤ Nat.card (GammaSp K A B_alt) :=
        Nat.card_le_card_of_injective (Subgroup.inclusion hGA_Sp) (Subgroup.inclusion_injective hGA_Sp)
      have hGsp := card_GammaSp_le_mul_Sp (p := p) (f := f) (d := d) hf (by omega) B_alt
      have hSp_proj := card_subgroup_GammaL_le_mul_proj (K := K) (V := A)
        (by rw [Module.finrank_fin_fun]; omega) ((Sp_le_GLV K A B_alt).trans (GLV_le_GammaL K A))
      have hKcard : Fintype.card K = p ^ f := by
        rw [Fintype.card_eq_nat_card, GaloisField.card p f (by omega)]
      rw [hKcard] at hSp_proj
      have hq2 : 2 ≤ p ^ f := by
        calc 2 ≤ p := (Fact.out : p.Prime).two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ f := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hf
      have hf_lt : f < p ^ f := by
        have := le_prime_pow_sub_one (Fact.out : p.Prime).two_le hf; omega
      have hqpos : 0 < p ^ f := by omega
      have hcoef : f * (p ^ f - 1) * (p ^ f - 1) < (p ^ f) ^ 6 := by
        calc f * (p ^ f - 1) * (p ^ f - 1)
            ≤ (p ^ f - 1) * (p ^ f) * (p ^ f) :=
              Nat.mul_le_mul (Nat.mul_le_mul (le_prime_pow_sub_one (Fact.out : p.Prime).two_le hf)
                (Nat.sub_le _ _)) (Nat.sub_le _ _)
          _ < (p ^ f) * (p ^ f) * (p ^ f) :=
              Nat.mul_lt_mul_of_pos_right
                (Nat.mul_lt_mul_of_pos_right (by omega : p ^ f - 1 < p ^ f) hqpos) hqpos
          _ = (p ^ f) ^ 3 := by ring
          _ ≤ (p ^ f) ^ 6 := Nat.pow_le_pow_right hqpos (by omega)
      calc Nat.card G_A ≤ Nat.card (GammaSp K A B_alt) := hGA_gam
        _ ≤ f * (p ^ f - 1) * Nat.card (Sp K A B_alt) := hGsp
        _ ≤ f * (p ^ f - 1) * ((p ^ f - 1) *
              Nat.card ((Sp K A B_alt |>.subgroupOf (GammaL K A)).map (projHom K A))) :=
            Nat.mul_le_mul_left _ hSp_proj
        _ = (f * (p ^ f - 1) * (p ^ f - 1)) *
              Nat.card ((Sp K A B_alt |>.subgroupOf (GammaL K A)).map (projHom K A)) := by ring
        _ < (p ^ f) ^ 6 * Nat.card ((Sp K A B_alt |>.subgroupOf (GammaL K A)).map (projHom K A)) :=
            Nat.mul_lt_mul_of_pos_right hcoef Nat.card_pos
    · refine Or.inl ⟨LinearEquiv.refl K A, Or.inr (Or.inl ⟨B_alt, hBa, hBnd, ?_⟩)⟩
      have hid : (permCongrHom (LinearEquiv.refl K A).toEquiv).toMonoidHom = MonoidHom.id (Perm A) :=
        MonoidHom.ext fun (g : Perm A) => Equiv.ext fun (x : A) => rfl
      rw [hid, Subgroup.map_id]
  · rcases hPrimLit.aschbacher.2.1 p f d B_alt G_A hf (by omega : 4 ≤ d) hBa hBnd hGA_Sp hSp with
      hC1 | hC2 | hC3 | hC4 | hC5 | hC6 | hC7 | ⟨_, Q, hQpol, hGA_O⟩ | ⟨M, hGAM, -, hClassS⟩
    · exact handle_non_c8 hPrimLit hf hd8 hb hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f (Or.inl hC1)
    · obtain ⟨l, W, hl, hWne, hdim, hsup, hdisj, -, hperm⟩ := hC2
      exact handle_non_c8 hPrimLit hf hd8 hb hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f (Or.inr (Or.inl ⟨l, W, hl, hWne, hdim, hsup, hdisj, hperm⟩))
    · obtain ⟨K', hF', hFin', hAlg', hMod', hST', r, hr, hfr, hgam, -⟩ := hC3
      let _ := hF'; let _ := hFin'; let _ := hAlg'; let _ := hMod'; let _ := hST'
      exact handle_non_c8 hPrimLit hf hd8 hb hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f (Or.inr (Or.inr (Or.inl ⟨K', hF', hFin', hAlg', hMod', hST', r, hr, hfr, hgam⟩)))
    · exact handle_non_c8 hPrimLit hf hd8 hb hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f (Or.inr (Or.inr (Or.inr (Or.inl hC4))))
    · exact handle_non_c8 hPrimLit hf hd8 hb hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hC5)))))
    · exact handle_non_c8 hPrimLit hf hd8 hb hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hC6))))))
    · exact handle_non_c8 hPrimLit hf hd8 hb hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hC7)))))))
    · have hQnd : (QuadraticMap.polarBilin Q).Nondegenerate := hQpol.symm ▸ hBnd
      exact c8_o_step hPrimLit hf hd8 hb hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f Q hQnd hGA_O
    · exact handle_non_c8 hPrimLit hf hd8 hb hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨M, hGAM, hClassS⟩)))))))

private lemma c8_fha_step (hPrimLit : PrimitiveLiterature)
    {p m f d b_ext : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd8 : 8 ≤ d)
    (hb : 1 ≤ b_ext) (hbd : b_ext ≤ d) (hmd : f * (d * b_ext) = m)
    [Nontrivial (Fin d → GaloisField p f)] [Nontrivial (Fin b_ext → GaloisField p f)]
    {G₀ : Subgroup (Perm (Fin m → ZMod p))}
    (hIrr : ∀ W : Submodule (ZMod p) (Fin m → ZMod p),
      (∀ g ∈ G₀, g '' (W : Set _) = (W : Set _)) → W = ⊥ ∨ W = ⊤)
    (ι : (Fin m → ZMod p) ≃+
      TensorProduct (GaloisField p f) (Fin d → GaloisField p f) (Fin b_ext → GaloisField p f))
    (ht : IsTensorSemilinear (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (πA : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p f) (Fin d → GaloisField p f))
    (πB : G₀.map (permCongrHom ι.toEquiv).toMonoidHom →*
      PGammaL (GaloisField p f) (Fin b_ext → GaloisField p f))
    (hcompat : ∀ (g : G₀.map (permCongrHom ι.toEquiv).toMonoidHom)
      (σ : GaloisField p f ≃+* GaloisField p f)
      (gA : Perm (Fin d → GaloisField p f)) (gB : Perm (Fin b_ext → GaloisField p f))
      (hgA : gA ∈ GammaL (GaloisField p f) (Fin d → GaloisField p f))
      (hgB : gB ∈ GammaL (GaloisField p f) (Fin b_ext → GaloisField p f)),
      (∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField p f] w) = (gA u) ⊗ₜ[GaloisField p f] (gB w)) →
      (πA g : Perm (ℙ (GaloisField p f) (Fin d → GaloisField p f))) = projPerm ⟨gA, hgA⟩ ∧
      (πB g : Perm (ℙ (GaloisField p f) (Fin b_ext → GaloisField p f))) = projPerm ⟨gB, hgB⟩)
    (hBig : (p ^ f) ^ (8 * d * b_ext) < Nat.card (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (hGA_big : (p ^ f) ^ (7 * d) < Nat.card (((πA.range.map (PGammaL _ _).subtype).comap
      (projHom (GaloisField p f) (Fin d → GaloisField p f))).map (GammaL _ _).subtype))
    (ih_d : ∀ d' < d, 1 ≤ d' → ∀ f' b' : ℕ, 1 ≤ f' → 1 ≤ b' → b' ≤ d' →
      f' * (d' * b') = m →
      ∀ [Nontrivial (Fin d' → GaloisField p f')] [Nontrivial (Fin b' → GaloisField p f')]
        (ι' : (Fin m → ZMod p) ≃+
          TensorProduct (GaloisField p f') (Fin d' → GaloisField p f') (Fin b' → GaloisField p f')),
        IsTensorSemilinear (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) →
        (p ^ f') ^ (8 * d' * b') < Nat.card (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) →
        IsLinearlyImprimitive (K := ZMod p) G₀ ∨ IsInF3 G₀)
    (ih_f : ∀ f' < f, 1 ≤ f' → ∀ b' : ℕ, 1 ≤ b' → b' ≤ d →
      f' * (d * b') = m →
      ∀ [Nontrivial (Fin d → GaloisField p f')] [Nontrivial (Fin b' → GaloisField p f')]
        (ι' : (Fin m → ZMod p) ≃+
          TensorProduct (GaloisField p f') (Fin d → GaloisField p f') (Fin b' → GaloisField p f')),
        IsTensorSemilinear (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) →
        (p ^ f') ^ (8 * d * b') < Nat.card (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) →
        IsLinearlyImprimitive (K := ZMod p) G₀ ∨ IsInF3 G₀)
    (hC8 : IsAschbacherC8GL p f d (((πA.range.map (PGammaL _ _).subtype).comap
      (projHom (GaloisField p f) (Fin d → GaloisField p f))).map (GammaL _ _).subtype)) :
    IsLinearlyImprimitive (K := ZMod p) G₀ ∨ IsInF3 G₀ := by
  rcases hC8 with ⟨-, B_alt, hBa, hBnd, hGA_Sp⟩ |
      ⟨f₀, σ, B_u, hf_eq, hσ_inv, hσ_ne, hB_u, hGA_U⟩ |
      ⟨Q, hQnd, hGA_O⟩
  · exact c8_sp_step hPrimLit hf hd8 hb hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
      ih_d ih_f B_alt hBa hBnd hGA_Sp
  · subst hf_eq
    have hf₀ : 1 ≤ f₀ := by omega
    exact c8_su_step hPrimLit hf₀ hd8 hb hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
      ih_d ih_f σ B_u hσ_inv hσ_ne hB_u hGA_U
  · exact c8_o_step hPrimLit hf hd8 hb hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
      ih_d ih_f Q hQnd hGA_O

private lemma fha_semilinear_aux (hPrimLit : PrimitiveLiterature)
    {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    {G₀ : Subgroup (Perm (Fin m → ZMod p))}
    (hIrr : ∀ W : Submodule (ZMod p) (Fin m → ZMod p),
      (∀ g ∈ G₀, g '' (W : Set _) = (W : Set _)) → W = ⊥ ∨ W = ⊤)
    (d f b_ext : ℕ) (hd1 : 1 ≤ d) (hf1 : 1 ≤ f) (hb1 : 1 ≤ b_ext)
    (hbd : b_ext ≤ d) (hmd : f * (d * b_ext) = m)
    (ι : (Fin m → ZMod p) ≃+
      TensorProduct (GaloisField p f) (Fin d → GaloisField p f) (Fin b_ext → GaloisField p f))
    (ht : IsTensorSemilinear (G₀.map (permCongrHom ι.toEquiv).toMonoidHom))
    (hBig : (p ^ f) ^ (8 * d * b_ext) < Nat.card (G₀.map (permCongrHom ι.toEquiv).toMonoidHom)) :
    IsLinearlyImprimitive (K := ZMod p) G₀ ∨ IsInF3 G₀ := by
  induction d using Nat.strong_induction_on generalizing f b_ext with
  | ind d ih_d_raw =>
  induction f using Nat.strong_induction_on generalizing b_ext with
  | ind f ih_f_raw =>
  let K := GaloisField p f
  let A := Fin d → K
  let B := Fin b_ext → K
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Nontrivial A := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, hd1⟩)⟩⟩
  let _ : Nontrivial B := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, hb1⟩)⟩⟩
  by_cases hd1_eq : d = 1
  · exfalso
    subst hd1_eq
    have hb1_eq : b_ext = 1 := by omega
    subst hb1_eq
    let e1 : TensorProduct K (Fin 1 → K) (Fin 1 → K) ≃ₗ[K] (Fin 1 → K) :=
      finProdTensorEquiv K 1 1
    let φ : G₀.map (permCongrHom ι.toEquiv).toMonoidHom → GammaL K (Fin 1 → K) := fun g =>
      ⟨(permCongrHom e1.toEquiv) g.1, by
        obtain ⟨σ, ha, hs⟩ := ht.le_gammaL g.2
        refine ⟨σ, fun x y => ?_, fun c x => ?_⟩
        · change e1 (g.1 (e1.symm (x + y))) = e1 (g.1 (e1.symm x)) + e1 (g.1 (e1.symm y))
          rw [e1.symm.map_add, ha, e1.map_add]
        · change e1 (g.1 (e1.symm (c • x))) = σ c • e1 (g.1 (e1.symm x))
          rw [e1.symm.map_smul, hs, e1.map_smul]⟩
    have hφ_inj : Function.Injective φ := fun a b h =>
      Subtype.ext ((permCongrHom e1.toEquiv).injective (congrArg Subtype.val h))
    have hcard_le : Nat.card (G₀.map (permCongrHom ι.toEquiv).toMonoidHom) ≤
        Nat.card (GammaL K (Fin 1 → K)) :=
      Nat.card_le_card_of_injective φ hφ_inj
    have hlt := card_GammaL_lt_pow_succ (p := p) (f := f) (d := 1) hf1 le_rfl
    have hqpos : 0 < p ^ f := pow_pos (Fact.out : p.Prime).pos f
    have hpow : (p ^ f) ^ (1 * 1 + 1) ≤ (p ^ f) ^ (8 * 1 * 1) :=
      Nat.pow_le_pow_right hqpos (by omega)
    exact absurd hBig (not_lt_of_ge (hcard_le.trans (hlt.le.trans hpow)))
  have hd2 : 2 ≤ d := by omega
  obtain ⟨πA, πB, hcompat, hd8, hGA_big⟩ := tensor_card_GA_lower hf1 hd2 hb1 hbd ht hBig
  let H_A := πA.range.map (PGammaL K A).subtype
  let G_A := (H_A.comap (projHom K A)).map (GammaL K A).subtype
  have hGA_gam : G_A ≤ GammaL K A := by
    rintro g ⟨y, -, rfl⟩; exact y.2
  have ih_d : ∀ d' < d, 1 ≤ d' → ∀ f' b' : ℕ, 1 ≤ f' → 1 ≤ b' → b' ≤ d' →
      f' * (d' * b') = m →
      ∀ [Nontrivial (Fin d' → GaloisField p f')] [Nontrivial (Fin b' → GaloisField p f')]
        (ι' : (Fin m → ZMod p) ≃+
          TensorProduct (GaloisField p f') (Fin d' → GaloisField p f') (Fin b' → GaloisField p f')),
        IsTensorSemilinear (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) →
        (p ^ f') ^ (8 * d' * b') < Nat.card (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) →
        IsLinearlyImprimitive (K := ZMod p) G₀ ∨ IsInF3 G₀ :=
    fun d' hd' hd'1 f' b' hf'1 hb'1 hbd' hmd' _ _ ι' ht' hBig' =>
      ih_d_raw d' hd' f' b' hd'1 hf'1 hb'1 hbd' hmd' ι' ht' hBig'
  have ih_f : ∀ f' < f, 1 ≤ f' → ∀ b' : ℕ, 1 ≤ b' → b' ≤ d →
      f' * (d * b') = m →
      ∀ [Nontrivial (Fin d → GaloisField p f')] [Nontrivial (Fin b' → GaloisField p f')]
        (ι' : (Fin m → ZMod p) ≃+
          TensorProduct (GaloisField p f') (Fin d → GaloisField p f') (Fin b' → GaloisField p f')),
        IsTensorSemilinear (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) →
        (p ^ f') ^ (8 * d * b') < Nat.card (G₀.map (permCongrHom ι'.toEquiv).toMonoidHom) →
        IsLinearlyImprimitive (K := ZMod p) G₀ ∨ IsInF3 G₀ :=
    fun f' hf' hf'1 b' hb'1 hbd' hmd' _ _ ι' ht' hBig' =>
      ih_f_raw f' hf' b' hf'1 hb'1 hbd' hmd' ι' ht' hBig'
  by_cases hSL : SLV K A ≤ G_A
  · refine Or.inr (lift_X_to_F3 hf1 (by omega : 3 ≤ d) hb1 hbd hmd ι ht πA πB hcompat hBig
      hSL le_rfl ?_ ?_ ?_ ?_ ?_)
    · refine ⟨fun ⟨x, hxS⟩ hx ⟨g, hg⟩ => ?_⟩
      exact (SLV_normal_GammaL (K := K) (d := d) (by omega : 2 ≤ d)).conj_mem
        ⟨x, GLV_le_GammaL K A (SLV_le_GLV K A hx)⟩ hx ⟨g, hGA_gam hg⟩
    · exact commutator_SLV_eq_self K (by omega : 3 ≤ d)
    · rw [← PSL_eq_map]
      exact PSL_isSimpleGroup (by omega : 3 ≤ d)
    · have hSL_proj := card_subgroup_GammaL_le_mul_proj (K := K) (V := A)
        (by rw [Module.finrank_fin_fun]; omega) ((SLV_le_GLV K A).trans (GLV_le_GammaL K A))
      have hKcard : Fintype.card K = p ^ f := by
        rw [Fintype.card_eq_nat_card, GaloisField.card p f (by omega)]
      rw [hKcard] at hSL_proj
      have hGA_gam_card : Nat.card G_A ≤ Nat.card (GammaL K A) :=
        Nat.card_le_card_of_injective (Subgroup.inclusion hGA_gam)
          (Subgroup.inclusion_injective hGA_gam)
      have hGsl := card_SLV_mul_le_GammaL (p := p) (f := f) (d := d) hf1 (by omega)
      have hq2 : 2 ≤ p ^ f := by
        calc 2 ≤ p := (Fact.out : p.Prime).two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ f := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hf1
      have hqpos : 0 < p ^ f := by omega
      have hcoef : f * (p ^ f - 1) * (p ^ f - 1) < (p ^ f) ^ 6 := by
        calc f * (p ^ f - 1) * (p ^ f - 1)
            ≤ (p ^ f - 1) * (p ^ f) * (p ^ f) :=
              Nat.mul_le_mul (Nat.mul_le_mul (le_prime_pow_sub_one (Fact.out : p.Prime).two_le hf1)
                (Nat.sub_le _ _)) (Nat.sub_le _ _)
          _ < (p ^ f) * (p ^ f) * (p ^ f) :=
              Nat.mul_lt_mul_of_pos_right
                (Nat.mul_lt_mul_of_pos_right (by omega : p ^ f - 1 < p ^ f) hqpos) hqpos
          _ = (p ^ f) ^ 3 := by ring
          _ ≤ (p ^ f) ^ 6 := Nat.pow_le_pow_right hqpos (by omega)
      calc Nat.card G_A ≤ Nat.card (GammaL K A) := hGA_gam_card
        _ ≤ f * (p ^ f - 1) * Nat.card (SLV K A) := hGsl
        _ ≤ f * (p ^ f - 1) * ((p ^ f - 1) *
              Nat.card ((SLV K A |>.subgroupOf (GammaL K A)).map (projHom K A))) :=
            Nat.mul_le_mul_left _ hSL_proj
        _ = (f * (p ^ f - 1) * (p ^ f - 1)) *
              Nat.card ((SLV K A |>.subgroupOf (GammaL K A)).map (projHom K A)) := by ring
        _ < (p ^ f) ^ 6 * Nat.card ((SLV K A |>.subgroupOf (GammaL K A)).map (projHom K A)) :=
            Nat.mul_lt_mul_of_pos_right hcoef Nat.card_pos
    · refine Or.inl ⟨LinearEquiv.refl K A, Or.inl ?_⟩
      have hid : (permCongrHom (LinearEquiv.refl K A).toEquiv).toMonoidHom = MonoidHom.id (Perm A) :=
        MonoidHom.ext fun (g : Perm A) => Equiv.ext fun (x : A) => rfl
      rw [hid, Subgroup.map_id]
  · rcases hPrimLit.aschbacher.1 p f d G_A hf1 (by omega : 2 ≤ d) hGA_gam hSL with
      hC1 | hC2 | hC3 | hC4 | hC5 | hC6 | hC7 | hC8 | ⟨M, hGAM, hClassS⟩
    · exact handle_non_c8 hPrimLit hf1 hd8 hb1 hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f (Or.inl hC1)
    · exact handle_non_c8 hPrimLit hf1 hd8 hb1 hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f (Or.inr (Or.inl hC2))
    · exact handle_non_c8 hPrimLit hf1 hd8 hb1 hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f (Or.inr (Or.inr (Or.inl hC3)))
    · exact handle_non_c8 hPrimLit hf1 hd8 hb1 hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f (Or.inr (Or.inr (Or.inr (Or.inl hC4))))
    · exact handle_non_c8 hPrimLit hf1 hd8 hb1 hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hC5)))))
    · exact handle_non_c8 hPrimLit hf1 hd8 hb1 hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hC6))))))
    · exact handle_non_c8 hPrimLit hf1 hd8 hb1 hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hC7)))))))
    · exact c8_fha_step hPrimLit hf1 hd8 hb1 hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f hC8
    · exact handle_non_c8 hPrimLit hf1 hd8 hb1 hbd hmd hIrr ι ht πA πB hcompat hBig hGA_big
        ih_d ih_f (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨M, hGAM, hClassS⟩)))))))

/-- **Affine `F-HA'` theorem** proved from `Aschbacher1984`, `Liebeck1985ClassS`,
and `PraegerSaxl1980`. -/
theorem fha_prime_of_aschbacher (hPrimLit : PrimitiveLiterature)
    (p : ℕ) [Fact p.Prime] (m : ℕ) (G₀ : Subgroup (Perm (Fin m → ZMod p)))
    (hm : 1 ≤ m) (hGL : G₀ ≤ GLV (ZMod p) (Fin m → ZMod p))
    (hIrr : ∀ W : Submodule (ZMod p) (Fin m → ZMod p),
      (∀ g ∈ G₀, g '' (W : Set _) = (W : Set _)) → W = ⊥ ∨ W = ⊤) :
    Nat.card G₀ ≤ (p ^ m) ^ 8 ∨ IsLinearlyImprimitive (K := ZMod p) G₀ ∨ IsInF3 G₀ := by
  by_cases hle : Nat.card G₀ ≤ (p ^ m) ^ 8
  · exact Or.inl hle
  · right
    have hBig0 : (p ^ m) ^ 8 < Nat.card G₀ := lt_of_not_ge hle
    let K := GaloisField p 1
    let A := Fin m → K
    let B := Fin 1 → K
    let eK : ZMod p ≃+* K := zmodRingEquivGaloisFieldOne p
    let eA : (Fin m → ZMod p) ≃+ A := AddEquiv.piCongrRight fun _ => eK.toAddEquiv
    have heA_smul : ∀ (c : ZMod p) (v : Fin m → ZMod p), eA (c • v) = eK c • eA v := fun c v => by
      ext i
      change eK (c * v i) = eK c * eK (v i)
      exact map_mul eK c (v i)
    let eB1 : K ≃ₗ[K] B :=
      { toFun := fun c _ => c
        invFun := fun f => f 0
        left_inv := fun _ => rfl
        right_inv := fun f => funext fun i => by rw [Fin.eq_zero i]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let eTen : A ≃ₗ[K] TensorProduct K A B :=
      (TensorProduct.rid K A).symm.trans (LinearEquiv.lTensor A eB1)
    have heTen_apply : ∀ u : A, eTen u = u ⊗ₜ[K] (fun _ => (1 : K)) := fun _ => rfl
    let ι : (Fin m → ZMod p) ≃+ TensorProduct K A B := eA.trans eTen.toAddEquiv
    have ht : IsTensorSemilinear (G₀.map (permCongrHom ι.toEquiv).toMonoidHom) := by
      refine isTensorSemilinear_of_add_split ?_ ?_
      · rintro _ ⟨g₀, hg₀, rfl⟩ x y
        change ι (g₀ (ι.symm (x + y))) = ι (g₀ (ι.symm x)) + ι (g₀ (ι.symm y))
        obtain ⟨L₀, hL₀⟩ := hGL hg₀
        have hg0_eq : g₀ = L₀.toEquiv := hL₀.symm
        rw [ι.symm.map_add, hg0_eq]
        change ι (L₀ (ι.symm x + ι.symm y)) = ι (L₀ (ι.symm x)) + ι (L₀ (ι.symm y))
        rw [map_add, ι.map_add]
      · rintro _ ⟨g₀, hg₀, rfl⟩
        obtain ⟨L₀, hL₀⟩ := hGL hg₀
        have hg0_eq : g₀ = L₀.toEquiv := hL₀.symm
        let gA : Perm A := (permCongrHom eA.toEquiv) g₀
        have haA : ∀ x y : A, gA (x + y) = gA x + gA y := fun x y => by
          change eA (g₀ (eA.symm (x + y))) = eA (g₀ (eA.symm x)) + eA (g₀ (eA.symm y))
          rw [eA.symm.map_add, hg0_eq]
          change eA (L₀ (eA.symm x + eA.symm y)) = eA (L₀ (eA.symm x)) + eA (L₀ (eA.symm y))
          rw [map_add, eA.map_add]
        have hsA : ∀ (c : K) (x : A), gA (c • x) = c • gA x := fun c x => by
          have he_sm : eA.symm (c • x) = eK.symm c • eA.symm x := by
            apply eA.injective
            rw [eA.apply_symm_apply, heA_smul, eK.apply_symm_apply, eA.apply_symm_apply]
          change eA (g₀ (eA.symm (c • x))) = c • eA (g₀ (eA.symm x))
          rw [he_sm, hg0_eq]
          change eA (L₀ (eK.symm c • eA.symm x)) = c • eA (L₀ (eA.symm x))
          rw [L₀.map_smul, heA_smul, eK.apply_symm_apply]
        refine ⟨RingEquiv.refl K, gA, 1, haA, hsA, fun _ _ => rfl, fun _ _ => rfl, fun u w => ?_⟩
        have hw_eq : w = w 0 • (fun _ : Fin 1 => (1 : K)) := by
          ext i; rw [Fin.eq_zero i]; simp
        nth_rw 1 [hw_eq]
        nth_rw 2 [hw_eq]
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← heTen_apply, Perm.one_apply]
        change ι (g₀ (ι.symm (eTen (w 0 • u)))) = (gA u) ⊗ₜ[K] (w 0 • (fun _ : Fin 1 => (1 : K)))
        have hι_symm : ι.symm (eTen (w 0 • u)) = eA.symm (w 0 • u) := by
          change eA.symm (eTen.symm (eTen (w 0 • u))) = eA.symm (w 0 • u)
          rw [eTen.symm_apply_apply]
        rw [hι_symm]
        change eTen (gA (w 0 • u)) = (gA u) ⊗ₜ[K] (w 0 • (fun _ : Fin 1 => (1 : K)))
        rw [heTen_apply, hsA, TensorProduct.smul_tmul]
    have hBig : (p ^ 1) ^ (8 * m * 1) < Nat.card (G₀.map (permCongrHom ι.toEquiv).toMonoidHom) := by
      have hcard_eq : Nat.card (G₀.map (permCongrHom ι.toEquiv).toMonoidHom) = Nat.card G₀ :=
        Nat.card_congr (Subgroup.equivMapOfInjective _ _ (permCongrHom ι.toEquiv).injective).symm.toEquiv
      have hpow_eq : (p ^ 1) ^ (8 * m * 1) = (p ^ m) ^ 8 := by
        rw [pow_one, mul_one, mul_comm 8 m, pow_mul]
      rw [hcard_eq, hpow_eq]
      exact hBig0
    exact fha_semilinear_aux hPrimLit hm hIrr m 1 1 hm le_rfl le_rfl hm
      (by ring) ι ht hBig

end FHACert

end GaloisGroups.E2E.Primitive
