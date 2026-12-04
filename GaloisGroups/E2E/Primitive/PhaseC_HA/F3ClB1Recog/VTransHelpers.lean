import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Recog.GroupCert
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Recog.ClassicalUpper
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Recog.ClassicalLower
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Recog.Char2SpIndex

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Equiv MulAction GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open scoped Classical Pointwise

noncomputable section

/-! ### Helper lemmas for translation-subgroup certification (`vTrans_le_of_form_and_orbits`) -/

theorem normal_isPretransitive_of_preprimitive {Ω : Type*} [Fintype Ω]
    {G N : Subgroup (Perm Ω)} (hprim : IsPreprimitive G Ω)
    (hNG : N ≤ G) (hnorm : (N.subgroupOf G).Normal) (hNne : N ≠ ⊥) :
    MulAction.IsPretransitive N Ω := by
  have htrG : MulAction.IsPretransitive G Ω := hprim.toIsPretransitive
  obtain ⟨g, hgN, hg1⟩ : ∃ g ∈ N, g ≠ 1 := by
    by_contra hall; push Not at hall
    exact hNne (eq_bot_iff.2 fun x hx => Subgroup.mem_bot.2 (hall x hx))
  obtain ⟨x, hgx⟩ : ∃ x : Ω, g x ≠ x := by
    by_contra hall; push Not at hall; exact hg1 (Equiv.ext hall)
  let B : Set Ω := MulAction.orbit N x
  have hstab : ∀ a : G, (a • B ∩ B).Nonempty → a • B = B := by
    intro a hne
    obtain ⟨y, ⟨z, ⟨⟨n₁, hn₁⟩, rfl⟩, hy1⟩, ⟨⟨n₂, hn₂⟩, hy2⟩⟩ := hne
    change a.1 (n₁ x) = y at hy1; change n₂ x = y at hy2
    ext w; constructor
    · rintro ⟨u, ⟨⟨n, hn⟩, rfl⟩, rfl⟩
      change a.1 (n x) ∈ B
      have hconj : a.1 * (n * n₁⁻¹) * a.1⁻¹ ∈ N := by
        have := hnorm.conj_mem ⟨n * n₁⁻¹, hNG (N.mul_mem hn (N.inv_mem hn₁))⟩
          (N.mul_mem hn (N.inv_mem hn₁)) a
        simpa [Subgroup.mem_subgroupOf] using this
      refine ⟨⟨(a.1 * (n * n₁⁻¹) * a.1⁻¹) * n₂, N.mul_mem hconj hn₂⟩, ?_⟩
      change (a.1 * (n * n₁⁻¹) * a.1⁻¹) (n₂ x) = a.1 (n x)
      rw [hy2, ← hy1]; simp
    · rintro ⟨⟨n, hn⟩, rfl⟩
      change n x ∈ a • B
      have hconj : a.1⁻¹ * (n * n₂⁻¹) * a.1 ∈ N := by
        have := hnorm.conj_mem ⟨n * n₂⁻¹, hNG (N.mul_mem hn (N.inv_mem hn₂))⟩
          (N.mul_mem hn (N.inv_mem hn₂)) a⁻¹
        simpa [Subgroup.mem_subgroupOf] using this
      refine ⟨(a.1⁻¹ * (n * n₂⁻¹) * a.1) (n₁ x), ⟨⟨(a.1⁻¹ * (n * n₂⁻¹) * a.1) * n₁,
        N.mul_mem hconj hn₁⟩, rfl⟩, ?_⟩
      change a.1 ((a.1⁻¹ * (n * n₂⁻¹) * a.1) (n₁ x)) = n x
      have h1 : a.1 (n₁ x) = n₂ x := hy1.trans hy2.symm
      simp only [Perm.mul_apply, h1, perm_apply_inv_self, perm_inv_apply_self]
  have hblock : MulAction.IsBlock G B := by
    intro g₁ g₂ hne
    by_contra hnd; apply hne
    rw [Set.not_disjoint_iff] at hnd
    obtain ⟨y, hy1, hy2⟩ := hnd
    have hne' : ((g₂⁻¹ * g₁) • B ∩ B).Nonempty :=
      ⟨g₂⁻¹ • y, ⟨by rw [mul_smul]; exact Set.smul_mem_smul_set hy1,
        by simpa using Set.smul_mem_smul_set (a := g₂⁻¹) hy2⟩⟩
    calc g₁ • B = g₂ • ((g₂⁻¹ * g₁) • B) := by rw [← mul_smul, mul_inv_cancel_left]
      _ = g₂ • B := by rw [hstab (g₂⁻¹ * g₁) hne']
  rcases hprim.isTrivialBlock_of_isBlock hblock with hsub | huniv
  · exfalso
    have hxB : x ∈ B := MulAction.mem_orbit_self x
    have hgxB : g x ∈ B := ⟨⟨g, hgN⟩, rfl⟩
    exact hgx (hsub hgxB hxB)
  · refine ⟨fun y z => ?_⟩
    have hy : y ∈ B := by rw [huniv]; trivial
    have hz : z ∈ B := by rw [huniv]; trivial
    obtain ⟨n₁, rfl⟩ := hy
    obtain ⟨n₂, rfl⟩ := hz
    exact ⟨n₂ * n₁⁻¹, by simp [mul_smul]⟩

/-- Upper bound for `C₃` over a field extension `K'/K` of degree `r ≥ 2`:
`4 * |Gamma{O,U,Sp}(K', V)| * q^{a0} < q^{a0*(a0-2)/2}` for `a0 ≥ 14`. -/
theorem c3_order_lt_classical_div_qa0 {p e a0 r : ℕ} [Fact p.Prime]
    (he : 1 ≤ e) (ha0 : 14 ≤ a0) (hr2 : 2 ≤ r) (hrd : r ∣ a0) :
    4 * (e * r * ((p ^ e) ^ r - 1) * ((p ^ e) ^ r) ^ ((a0 / r) * (a0 / r + 1) / 2)) * (p ^ e) ^ a0 <
      (p ^ e) ^ (a0 * (a0 - 2) / 2) := by
  set q := p ^ e
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ q := calc 2 ≤ p ^ 1 := by simpa using hp2
    _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  have he_lt_q : e < q := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp2 e)
  set d' := a0 / r
  have hrd' : r * d' = a0 := Nat.mul_div_cancel' hrd
  have hd'_pos : 1 ≤ d' := by
    rcases Nat.eq_zero_or_pos d' with hd0 | hdpos
    · rw [hd0, mul_zero] at hrd'; omega
    · exact hdpos
  have hr_le : r ≤ a0 := by nlinarith
  have hgap : a0 - 2 + (r * (d' * (d' + 1) / 2) + r + a0) ≤ a0 * (a0 - 2) / 2 := by
    have htri_all : ∀ k : ℕ, 2 * (k * (k + 1) / 2) = k * (k + 1) := fun k => by
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have : (t + t) * (t + t + 1) = 2 * (t * (2 * t + 1)) := by ring
        rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
      · have : (2 * t + 1) * (2 * t + 1 + 1) = 2 * ((2 * t + 1) * (t + 1)) := by ring
        rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
    have htri := htri_all d'
    have h2lhs : 2 * (r * (d' * (d' + 1) / 2)) = a0 * (d' + 1) := by
      calc 2 * (r * (d' * (d' + 1) / 2)) = r * (2 * (d' * (d' + 1) / 2)) := by ring
        _ = r * (d' * (d' + 1)) := by rw [htri]
        _ = (r * d') * (d' + 1) := by ring
        _ = a0 * (d' + 1) := by rw [hrd']
    set m := a0 - 2
    have hm : a0 = m + 2 := by omega
    have h2a0 : a0 * m ≤ 2 * (a0 * m / 2) + 1 := by omega
    suffices h2 : 2 * (m + (r * (d' * (d' + 1) / 2) + r + a0)) ≤ 2 * (a0 * m / 2) by omega
    rcases eq_or_lt_of_le hd'_pos with hd1 | hd2
    · rw [← hd1] at h2lhs
      nlinarith
    · rcases eq_or_lt_of_le hr2 with hr_eq2 | hr3
      · have h2d' : 2 * d' = a0 := by rw [hr_eq2]; exact hrd'
        have ha0_even : 2 * (a0 * m / 2) = a0 * m := by
          have : a0 * m = 2 * (d' * m) := by rw [← h2d']; ring
          rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
        nlinarith
      · have h3d' : 3 * d' ≤ a0 := by rw [← hrd']; exact Nat.mul_le_mul_right d' hr3
        have h2r : 2 * r ≤ a0 := by rw [← hrd', mul_comm 2 r]; exact Nat.mul_le_mul_left r hd2
        nlinarith
  have h4a0 : 4 * a0 < 2 ^ (a0 - 3) := by
    have haux : ∀ n : ℕ, 14 ≤ n → 4 * n < 2 ^ (n - 3) := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ m hm ih => rw [show m + 1 - 3 = (m - 3) + 1 by omega, pow_succ]; omega
    exact haux a0 ha0
  have h4er_lt : 4 * (e * r) < q ^ (a0 - 2) := by
    calc 4 * (e * r) = e * (4 * r) := by ring
      _ ≤ e * (4 * a0) := Nat.mul_le_mul_left e (Nat.mul_le_mul_left 4 hr_le)
      _ < q * q ^ (a0 - 3) :=
          Nat.mul_lt_mul_of_lt_of_le he_lt_q
            (le_of_lt (lt_of_lt_of_le h4a0 (Nat.pow_le_pow_left hq2 _))) (by positivity)
      _ = q ^ (a0 - 2) := by rw [← pow_succ', show a0 - 3 + 1 = a0 - 2 by omega]
  calc 4 * (e * r * (q ^ r - 1) * (q ^ r) ^ (d' * (d' + 1) / 2)) * q ^ a0
      = (4 * (e * r)) * ((q ^ r - 1) * q ^ (r * (d' * (d' + 1) / 2)) * q ^ a0) := by
        rw [← pow_mul]; ring
    _ ≤ (4 * (e * r)) * (q ^ r * q ^ (r * (d' * (d' + 1) / 2)) * q ^ a0) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le _ 1)))
    _ = (4 * (e * r)) * q ^ (r * (d' * (d' + 1) / 2) + r + a0) := by
        rw [← pow_add, ← pow_add]; congr 2; ring
    _ < q ^ (a0 - 2) * q ^ (r * (d' * (d' + 1) / 2) + r + a0) :=
        Nat.mul_lt_mul_of_pos_right h4er_lt (by positivity)
    _ = q ^ ((a0 - 2) + (r * (d' * (d' + 1) / 2) + r + a0)) := (pow_add _ _ _).symm
    _ ≤ q ^ (a0 * (a0 - 2) / 2) := Nat.pow_le_pow_right (by omega) hgap

/-! #### Pure-arithmetic orbit/index inequalities -/

theorem vtrans_C2a_H_bound {p e a0 : ℕ} (hp2 : 2 ≤ p) (he : 1 ≤ e) (ha0 : 14 ≤ a0) :
    4 * (p ^ e) ^ 2 * (a0 * (p ^ e - 1)) < (p ^ e) ^ a0 := by
  have hq2 : 2 ≤ p ^ e := calc 2 ≤ p ^ 1 := by simpa using hp2
    _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  have h4a : 4 * a0 < 2 ^ (a0 - 3) := by
    have haux : ∀ n : ℕ, 14 ≤ n → 4 * n < 2 ^ (n - 3) := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ m hm ih => rw [show m + 1 - 3 = (m - 3) + 1 by omega, pow_succ]; omega
    exact haux a0 ha0
  calc 4 * (p ^ e) ^ 2 * (a0 * (p ^ e - 1)) < 4 * a0 * (p ^ e) ^ 3 := by
        have : p ^ e - 1 < p ^ e := by omega
        have : 0 < 4 * (p ^ e) ^ 2 * a0 := by positivity
        nlinarith
    _ < (p ^ e) ^ (a0 - 3) * (p ^ e) ^ 3 :=
        Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le h4a (Nat.pow_le_pow_left hq2 _)) (by positivity)
    _ = (p ^ e) ^ a0 := by rw [← pow_add, show a0 - 3 + 3 = a0 by omega]

theorem vtrans_C2b_H_bound {p e a0 : ℕ} (hp2 : 2 ≤ p) (he : 1 ≤ e) (ha0 : 14 ≤ a0) :
    4 * (p ^ e) ^ 2 * ((a0 / 2) * (p ^ e) ^ (a0 / 2)) ≤ (p ^ e) ^ a0 := by
  have hq2 : 2 ≤ p ^ e := calc 2 ≤ p ^ 1 := by simpa using hp2
    _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  have h2a : 2 * a0 < 2 ^ (a0 - a0 / 2 - 2) := by
    have haux : ∀ k : ℕ, 7 ≤ k → 4 * k + 2 < 2 ^ (k - 2) := fun k hk => by
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ m hm ih => rw [show m + 1 - 2 = (m - 2) + 1 by omega, pow_succ]; omega
    rcases Nat.even_or_odd a0 with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk7 : 7 ≤ k := by omega
      have heq : a0 - a0 / 2 - 2 = k - 2 := by omega
      rw [heq]; have := haux k hk7; omega
    · have hk7 : 7 ≤ k := by omega
      have heq : a0 - a0 / 2 - 2 = k - 1 := by omega
      rw [heq]
      have h1 := haux k hk7
      have h2 : 2 ^ (k - 2) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have hlt : 4 * (p ^ e) ^ 2 * ((a0 / 2) * (p ^ e) ^ (a0 / 2)) < (p ^ e) ^ a0 := by
    calc 4 * (p ^ e) ^ 2 * ((a0 / 2) * (p ^ e) ^ (a0 / 2))
        = (4 * (a0 / 2)) * ((p ^ e) ^ (a0 / 2) * (p ^ e) ^ 2) := by ring
      _ ≤ 2 * a0 * (p ^ e) ^ (a0 / 2 + 2) := by rw [pow_add]; exact Nat.mul_le_mul_right _ (by omega)
      _ < (p ^ e) ^ (a0 - a0 / 2 - 2) * (p ^ e) ^ (a0 / 2 + 2) :=
          Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le h2a (Nat.pow_le_pow_left hq2 _)) (by positivity)
      _ = (p ^ e) ^ a0 := by rw [← pow_add, show a0 - a0 / 2 - 2 + (a0 / 2 + 2) = a0 by omega]
  exact hlt.le

theorem vtrans_S_H_bound {p a0 : ℕ} (hp2 : 2 ≤ p) (ha0 : 14 ≤ a0) :
    4 * p ^ 2 * ((p - 1) * ((a0 + 2) * (a0 + 2))) < p ^ a0 := by
  have h4a : 4 * (a0 + 2) * (a0 + 2) < 2 ^ (a0 - 3) := by
    have haux : ∀ n : ℕ, 14 ≤ n → 4 * (n + 2) * (n + 2) < 2 ^ (n - 3) := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        rw [show m + 1 - 3 = (m - 3) + 1 by omega, pow_succ]
        have : 4 * (m + 1 + 2) * (m + 1 + 2) ≤ 2 * (4 * (m + 2) * (m + 2)) := by nlinarith
        omega
    exact haux a0 ha0
  calc 4 * p ^ 2 * ((p - 1) * ((a0 + 2) * (a0 + 2)))
      < (4 * (a0 + 2) * (a0 + 2)) * p ^ 3 := by
        have : p - 1 < p := by omega
        have : 0 < 4 * p ^ 2 * ((a0 + 2) * (a0 + 2)) := by positivity
        nlinarith
    _ < p ^ (a0 - 3) * p ^ 3 :=
        Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le h4a (Nat.pow_le_pow_left hp2 _)) (by positivity)
    _ = p ^ a0 := by rw [← pow_add, show a0 - 3 + 3 = a0 by omega]

theorem vtrans_orth_bounds {p e a0 I : ℕ} (hp2 : 2 ≤ p) (he : 1 ≤ e) (ha0 : 14 ≤ a0)
    (he1_ha15 : e = 1 → 15 ≤ a0)
    (hI : I ≤ (if p = 2 then 2 else 4) * e * (p ^ e - 1)) :
    (2 ≤ e → (4 * (p ^ e) ^ 2 * I * (p ^ e - 1)) ^ 2 < (p ^ e) ^ a0) ∧
    (e = 1 → 4 * (p ^ e) ^ 2 * I * ((p - 1) * ((a0 + 2) * (a0 + 2))) < p ^ a0) ∧
    4 * (p ^ e) ^ 2 * I * (a0 * (p ^ e - 1)) < (p ^ e) ^ a0 ∧
    4 * (p ^ e) ^ 2 * I * ((a0 / 2) * (p ^ e) ^ (a0 / 2)) ≤ (p ^ e) ^ a0 ∧
    4 * (p ^ e) ^ 2 * I * (p ^ e) ^ (a0 / 2) ≤ (p ^ e) ^ a0 := by
  have he_lt_q : e < p ^ e := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp2 e)
  have hI_4 : I ≤ 4 * e * (p ^ e - 1) := hI.trans (by split_ifs <;> nlinarith)
  have h2e_aux : ∀ n : ℕ, 2 ≤ n → 2 * n ≤ 2 ^ n := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ m hm ih => rw [pow_succ]; omega
  have hI_le : 4 * (p ^ e) ^ 2 * I ≤ (p ^ e) ^ 7 := by
    rcases eq_or_lt_of_le he with rfl | he2
    · rw [pow_one]
      rcases eq_or_lt_of_le hp2 with rfl | hp3
      · have hI2 : I ≤ 2 := by simpa using hI
        calc 4 * 2 ^ 2 * I ≤ 32 := by nlinarith
          _ ≤ 2 ^ 7 := by norm_num
      · calc 4 * p ^ 2 * I ≤ 4 * p ^ 2 * (4 * 1 * (p - 1)) := by
              simpa using Nat.mul_le_mul_left (4 * p ^ 2) hI_4
          _ ≤ 16 * p ^ 3 := by have : p - 1 ≤ p := Nat.sub_le _ 1; nlinarith
          _ ≤ p ^ 7 := by
              have h16 : 16 ≤ p ^ 4 := calc 16 ≤ 3 ^ 4 := by norm_num
                _ ≤ p ^ 4 := Nat.pow_le_pow_left hp3 4
              calc 16 * p ^ 3 ≤ p ^ 4 * p ^ 3 := Nat.mul_le_mul_right _ h16
                _ = p ^ 7 := by ring
    · have hq4 : 4 ≤ p ^ e := calc 4 = 2 ^ 2 := by norm_num
        _ ≤ p ^ 2 := Nat.pow_le_pow_left hp2 2
        _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he2
      have h16 : 16 ≤ (p ^ e) ^ 2 := by nlinarith
      calc 4 * (p ^ e) ^ 2 * I ≤ 4 * (p ^ e) ^ 2 * (4 * e * (p ^ e - 1)) := Nat.mul_le_mul_left _ hI_4
        _ = 16 * (p ^ e) ^ 2 * e * (p ^ e - 1) := by ring
        _ ≤ (p ^ e) ^ 2 * (p ^ e) ^ 2 * (p ^ e) * (p ^ e) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ h16) he_lt_q.le) (Nat.sub_le _ 1)
        _ = (p ^ e) ^ 6 := by ring
        _ ≤ (p ^ e) ^ 7 := Nat.pow_le_pow_right (by omega) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro he2
    have hq4 : 4 ≤ p ^ e := calc 4 = 2 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp2 2
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he2
    have h2e : 2 * e ≤ p ^ e := (h2e_aux e he2).trans (Nat.pow_le_pow_left hp2 e)
    have hbase : 4 * (p ^ e) ^ 2 * I * (p ^ e - 1) < 2 * (p ^ e) ^ 6 := by
      calc 4 * (p ^ e) ^ 2 * I * (p ^ e - 1)
          ≤ 4 * (p ^ e) ^ 2 * (4 * e * (p ^ e - 1)) * (p ^ e - 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hI_4)
        _ = 2 * 4 * (2 * e) * (p ^ e) ^ 2 * (p ^ e - 1) * (p ^ e - 1) := by ring
        _ ≤ 2 * (p ^ e) * (p ^ e) * (p ^ e) ^ 2 * (p ^ e - 1) * (p ^ e - 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hq4) h2e)))
        _ < 2 * (p ^ e) * (p ^ e) * (p ^ e) ^ 2 * (p ^ e) * (p ^ e) := by
            have : (p ^ e - 1) * (p ^ e - 1) < p ^ e * p ^ e :=
              Nat.mul_lt_mul_of_lt_of_le (by omega) (Nat.sub_le _ 1) (by omega)
            have : 0 < 2 * p ^ e * p ^ e * (p ^ e) ^ 2 := by positivity
            nlinarith
        _ = 2 * (p ^ e) ^ 6 := by ring
    calc (4 * (p ^ e) ^ 2 * I * (p ^ e - 1)) ^ 2 < (2 * (p ^ e) ^ 6) ^ 2 := Nat.pow_lt_pow_left hbase (by norm_num)
      _ = 4 * (p ^ e) ^ 12 := by ring
      _ ≤ (p ^ e) ^ 13 := by rw [show (13 : ℕ) = 1 + 12 by norm_num, pow_add, pow_one]; exact Nat.mul_le_mul_right _ hq4
      _ < (p ^ e) ^ a0 := Nat.pow_lt_pow_right (by omega) (by omega)
  · intro he1; have ha15 : 15 ≤ a0 := he1_ha15 he1; subst he1; rw [pow_one]
    rcases eq_or_lt_of_le hp2 with rfl | hp3
    · have hI2 : I ≤ 2 := by simpa using hI
      have hlt : 32 * (a0 + 2) ^ 2 < 2 ^ a0 := by
        have haux : ∀ n : ℕ, 15 ≤ n → 32 * (n + 2) ^ 2 < 2 ^ n := fun n hn => by
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ m hm ih =>
            rw [pow_succ 2 m]
            have : 32 * (m + 1 + 2) ^ 2 ≤ 2 * (32 * (m + 2) ^ 2) := by nlinarith
            omega
        exact haux a0 ha15
      calc 4 * 2 ^ 2 * I * ((2 - 1) * ((a0 + 2) * (a0 + 2))) ≤ 32 * (a0 + 2) ^ 2 := by nlinarith
        _ < 2 ^ a0 := hlt
    · have h16 : 16 * (a0 + 2) ^ 2 < 3 ^ (a0 - 4) := by
        have haux : ∀ n : ℕ, 15 ≤ n → 16 * (n + 2) ^ 2 < 3 ^ (n - 4) := fun n hn => by
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ m hm ih =>
            rw [show m + 1 - 4 = (m - 4) + 1 by omega, pow_succ 3 (m - 4)]
            have : 16 * (m + 1 + 2) ^ 2 ≤ 3 * (16 * (m + 2) ^ 2) := by nlinarith
            omega
        exact haux a0 ha15
      calc 4 * p ^ 2 * I * ((p - 1) * ((a0 + 2) * (a0 + 2)))
          ≤ 4 * p ^ 2 * (4 * 1 * (p - 1)) * ((p - 1) * ((a0 + 2) * (a0 + 2))) := by
            have h := hI_4; rw [pow_one] at h; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
        _ = (16 * (a0 + 2) ^ 2) * (p ^ 2 * (p - 1) * (p - 1)) := by ring
        _ ≤ (16 * (a0 + 2) ^ 2) * p ^ 4 := by
            apply Nat.mul_le_mul_left
            have : (p - 1) * (p - 1) ≤ p * p := Nat.mul_le_mul (Nat.sub_le _ 1) (Nat.sub_le _ 1)
            nlinarith
        _ < p ^ (a0 - 4) * p ^ 4 :=
            Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le h16 (Nat.pow_le_pow_left hp3 _)) (by positivity)
        _ = p ^ a0 := by rw [← pow_add, show a0 - 4 + 4 = a0 by omega]
  · rcases eq_or_lt_of_le he with rfl | he2
    · rw [pow_one]
      rcases eq_or_lt_of_le hp2 with rfl | hp3
      · have hI2 : I ≤ 2 := by simpa using hI
        have h32 : 32 * a0 < 2 ^ a0 := by
          have haux : ∀ n : ℕ, 14 ≤ n → 32 * n < 2 ^ n := fun n hn => by
            induction n, hn using Nat.le_induction with
            | base => norm_num
            | succ m hm ih => rw [pow_succ]; omega
          exact haux a0 ha0
        calc 4 * 2 ^ 2 * I * (a0 * (2 - 1)) ≤ 32 * a0 := by nlinarith
          _ < 2 ^ a0 := h32
      · have h16 : 16 * a0 < 3 ^ (a0 - 4) := by
          have haux : ∀ n : ℕ, 14 ≤ n → 16 * n < 3 ^ (n - 4) := fun n hn => by
            induction n, hn using Nat.le_induction with
            | base => norm_num
            | succ m hm ih => rw [show m + 1 - 4 = (m - 4) + 1 by omega, pow_succ]; omega
          exact haux a0 ha0
        calc 4 * p ^ 2 * I * (a0 * (p - 1))
            ≤ 4 * p ^ 2 * (4 * 1 * (p - 1)) * (a0 * (p - 1)) := by
              have h := hI_4; rw [pow_one] at h; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
          _ = (16 * a0) * (p ^ 2 * ((p - 1) * (p - 1))) := by ring
          _ ≤ (16 * a0) * p ^ 4 := by
              calc (16 * a0) * (p ^ 2 * ((p - 1) * (p - 1)))
                  ≤ (16 * a0) * (p ^ 2 * (p * p)) :=
                    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.sub_le _ 1) (Nat.sub_le _ 1)))
                _ = (16 * a0) * p ^ 4 := by ring
          _ < p ^ (a0 - 4) * p ^ 4 :=
              Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le h16 (Nat.pow_le_pow_left hp3 _)) (by positivity)
          _ = p ^ a0 := by rw [← pow_add, show a0 - 4 + 4 = a0 by omega]
    · have hq4 : 4 ≤ p ^ e := calc 4 = 2 ^ 2 := by norm_num
        _ ≤ p ^ 2 := Nat.pow_le_pow_left hp2 2
        _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he2
      have ha_lt : a0 < 4 ^ (a0 - 7) := by
        have haux : ∀ n : ℕ, 14 ≤ n → n < 4 ^ (n - 7) := fun n hn => by
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ m hm ih => rw [show m + 1 - 7 = (m - 7) + 1 by omega, pow_succ]; omega
        exact haux a0 ha0
      have hI6 : 4 * (p ^ e) ^ 2 * I ≤ (p ^ e) ^ 6 := by
        have h16 : 16 ≤ (p ^ e) ^ 2 := by nlinarith
        calc 4 * (p ^ e) ^ 2 * I ≤ 4 * (p ^ e) ^ 2 * (4 * e * (p ^ e - 1)) := Nat.mul_le_mul_left _ hI_4
          _ = 16 * (p ^ e) ^ 2 * e * (p ^ e - 1) := by ring
          _ ≤ (p ^ e) ^ 2 * (p ^ e) ^ 2 * (p ^ e) * (p ^ e) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ h16) he_lt_q.le) (Nat.sub_le _ 1)
          _ = (p ^ e) ^ 6 := by ring
      calc 4 * (p ^ e) ^ 2 * I * (a0 * (p ^ e - 1))
          ≤ (p ^ e) ^ 6 * (a0 * (p ^ e)) := Nat.mul_le_mul hI6 (Nat.mul_le_mul_left a0 (Nat.sub_le _ 1))
        _ = a0 * (p ^ e) ^ 7 := by ring
        _ < (p ^ e) ^ (a0 - 7) * (p ^ e) ^ 7 :=
            Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le ha_lt (Nat.pow_le_pow_left hq4 _)) (by positivity)
        _ = (p ^ e) ^ a0 := by rw [← pow_add, show a0 - 7 + 7 = a0 by omega]
  · rcases eq_or_lt_of_le he with rfl | he2
    · have ha15 : 15 ≤ a0 := he1_ha15 rfl
      rw [pow_one]
      rcases eq_or_lt_of_le hp2 with rfl | hp3
      · have hI2 : I ≤ 2 := by simpa using hI
        have hle : 32 * (a0 / 2) ≤ 2 ^ (a0 - a0 / 2) := by
          have haux_even : ∀ k : ℕ, 8 ≤ k → 32 * k ≤ 2 ^ k := fun k hk => by
            induction k, hk using Nat.le_induction with
            | base => norm_num
            | succ m hm ih => rw [pow_succ]; omega
          have haux_odd : ∀ k : ℕ, 7 ≤ k → 32 * k ≤ 2 ^ (k + 1) := fun k hk => by
            induction k, hk using Nat.le_induction with
            | base => norm_num
            | succ m hm ih => rw [pow_succ]; omega
          rcases Nat.even_or_odd a0 with ⟨k, hk⟩ | ⟨k, hk⟩
          · have hk8 : 8 ≤ k := by omega
            have heq : a0 - a0 / 2 = k := by omega
            have hdiv : a0 / 2 = k := by omega
            rw [heq, hdiv]; exact haux_even k hk8
          · have hk7 : 7 ≤ k := by omega
            have heq : a0 - a0 / 2 = k + 1 := by omega
            have hdiv : a0 / 2 = k := by omega
            rw [heq, hdiv]; exact haux_odd k hk7
        calc 4 * 2 ^ 2 * I * ((a0 / 2) * 2 ^ (a0 / 2))
            ≤ (32 * (a0 / 2)) * 2 ^ (a0 / 2) := by
              have : 4 * 2 ^ 2 * I ≤ 32 := by nlinarith
              calc _ = (4 * 2 ^ 2 * I) * (a0 / 2) * 2 ^ (a0 / 2) := by ring
                _ ≤ 32 * (a0 / 2) * 2 ^ (a0 / 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
          _ ≤ 2 ^ (a0 - a0 / 2) * 2 ^ (a0 / 2) := Nat.mul_le_mul_right _ hle
          _ = 2 ^ a0 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      · have hlt : 16 * (a0 / 2) < 3 ^ (a0 - a0 / 2 - 3) := by
          have haux8 : ∀ k : ℕ, 8 ≤ k → 16 * k < 3 ^ (k - 3) := fun k hk => by
            induction k, hk using Nat.le_induction with
            | base => norm_num
            | succ m hm ih => rw [show m + 1 - 3 = (m - 3) + 1 by omega, pow_succ]; omega
          have haux7 : ∀ k : ℕ, 7 ≤ k → 16 * k < 3 ^ (k - 2) := fun k hk => by
            induction k, hk using Nat.le_induction with
            | base => norm_num
            | succ m hm ih => rw [show m + 1 - 2 = (m - 2) + 1 by omega, pow_succ]; omega
          rcases Nat.even_or_odd a0 with ⟨k, hk⟩ | ⟨k, hk⟩
          · have hk8 : 8 ≤ k := by omega
            have heq : a0 - a0 / 2 - 3 = k - 3 := by omega
            have hdiv : a0 / 2 = k := by omega
            rw [heq, hdiv]; exact haux8 k hk8
          · have hk7 : 7 ≤ k := by omega
            have heq : a0 - a0 / 2 - 3 = k - 2 := by omega
            have hdiv : a0 / 2 = k := by omega
            rw [heq, hdiv]; exact haux7 k hk7
        have hlt2 : 4 * p ^ 2 * I * ((a0 / 2) * p ^ (a0 / 2)) < p ^ a0 := by
          calc 4 * p ^ 2 * I * ((a0 / 2) * p ^ (a0 / 2))
              ≤ 4 * p ^ 2 * (4 * 1 * (p - 1)) * ((a0 / 2) * p ^ (a0 / 2)) := by
                have h := hI_4; rw [pow_one] at h; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
            _ = (16 * (a0 / 2)) * (p ^ 2 * (p - 1) * p ^ (a0 / 2)) := by ring
            _ ≤ (16 * (a0 / 2)) * p ^ (a0 / 2 + 3) := by
                calc (16 * (a0 / 2)) * (p ^ 2 * (p - 1) * p ^ (a0 / 2))
                    ≤ (16 * (a0 / 2)) * (p ^ 2 * p * p ^ (a0 / 2)) :=
                      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ 1)))
                  _ = (16 * (a0 / 2)) * p ^ (a0 / 2 + 3) := by rw [pow_add]; ring
            _ < p ^ (a0 - a0 / 2 - 3) * p ^ (a0 / 2 + 3) :=
                Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le hlt (Nat.pow_le_pow_left hp3 _)) (by positivity)
            _ = p ^ a0 := by rw [← pow_add, show a0 - a0 / 2 - 3 + (a0 / 2 + 3) = a0 by omega]
        exact hlt2.le
    · have hq4 : 4 ≤ p ^ e := calc 4 = 2 ^ 2 := by norm_num
        _ ≤ p ^ 2 := Nat.pow_le_pow_left hp2 2
        _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he2
      have h2e : 2 * e ≤ p ^ e := (h2e_aux e he2).trans (Nat.pow_le_pow_left hp2 e)
      have hlt : 2 * (a0 / 2) < 4 ^ (a0 - a0 / 2 - 5) := by
        have haux : ∀ k : ℕ, 7 ≤ k → 2 * k < 4 ^ (k - 5) := fun k hk => by
          induction k, hk using Nat.le_induction with
          | base => norm_num
          | succ m hm ih => rw [show m + 1 - 5 = (m - 5) + 1 by omega, pow_succ]; omega
        exact lt_of_lt_of_le (haux (a0 / 2) (by omega)) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h2I : 4 * (p ^ e) ^ 2 * I ≤ 2 * (p ^ e) ^ 5 := by
        calc 4 * (p ^ e) ^ 2 * I ≤ 4 * (p ^ e) ^ 2 * (4 * e * (p ^ e - 1)) := Nat.mul_le_mul_left _ hI_4
          _ = 2 * 4 * (2 * e) * (p ^ e) ^ 2 * (p ^ e - 1) := by ring
          _ ≤ 2 * (p ^ e) * (p ^ e) * (p ^ e) ^ 2 * (p ^ e) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hq4) h2e)) (Nat.sub_le _ 1)
          _ = 2 * (p ^ e) ^ 5 := by ring
      have hlt2 : 4 * (p ^ e) ^ 2 * I * ((a0 / 2) * (p ^ e) ^ (a0 / 2)) < (p ^ e) ^ a0 := by
        calc 4 * (p ^ e) ^ 2 * I * ((a0 / 2) * (p ^ e) ^ (a0 / 2))
            ≤ (2 * (a0 / 2)) * (p ^ e) ^ (a0 / 2 + 5) := by
              calc _ ≤ (2 * (p ^ e) ^ 5) * ((a0 / 2) * (p ^ e) ^ (a0 / 2)) := Nat.mul_le_mul_right _ h2I
                _ = (2 * (a0 / 2)) * (p ^ e) ^ (a0 / 2 + 5) := by rw [pow_add]; ring
          _ < (p ^ e) ^ (a0 - a0 / 2 - 5) * (p ^ e) ^ (a0 / 2 + 5) :=
              Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le hlt (Nat.pow_le_pow_left hq4 _)) (by positivity)
          _ = (p ^ e) ^ a0 := by rw [← pow_add, show a0 - a0 / 2 - 5 + (a0 / 2 + 5) = a0 by omega]
      exact hlt2.le
  · calc 4 * (p ^ e) ^ 2 * I * (p ^ e) ^ (a0 / 2) ≤ (p ^ e) ^ 7 * (p ^ e) ^ (a0 / 2) := Nat.mul_le_mul_right _ hI_le
      _ = (p ^ e) ^ (7 + a0 / 2) := (pow_add _ _ _).symm
      _ ≤ (p ^ e) ^ a0 := Nat.pow_le_pow_right (by omega) (by omega)

theorem vtrans_sp_bounds {p e a0 : ℕ} (hp2 : 2 ≤ p) (he : 1 ≤ e) (ha0 : 14 ≤ a0) :
    (2 ≤ e → (4 * (p ^ e) ^ 2 * (e * (p ^ e - 1)) * (p ^ e - 1)) ^ 2 < (p ^ e) ^ a0) ∧
    (e = 1 → 4 * (p ^ e) ^ 2 * (e * (p ^ e - 1)) * ((p - 1) * ((a0 + 2) * (a0 + 2))) < p ^ a0) ∧
    4 * (p ^ e) ^ 2 * (e * (p ^ e - 1)) * (a0 * (p ^ e - 1)) < (p ^ e) ^ a0 ∧
    4 * (p ^ e) ^ 2 * (e * (p ^ e - 1)) * ((a0 / 2) * (p ^ e) ^ (a0 / 2)) ≤ (p ^ e) ^ a0 ∧
    4 * (p ^ e) ^ 2 * (e * (p ^ e - 1)) * (p ^ e) ^ (a0 / 2) ≤ (p ^ e) ^ a0 := by
  have hq2 : 2 ≤ p ^ e := calc 2 ≤ p ^ 1 := by simpa using hp2
    _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  have he_lt_q : e < p ^ e := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp2 e)
  have h2e_aux : ∀ n : ℕ, 2 ≤ n → 2 * n ≤ 2 ^ n := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ m hm ih => rw [pow_succ]; omega
  have hI_le : 4 * (p ^ e) ^ 2 * (e * (p ^ e - 1)) ≤ (p ^ e) ^ 6 := by
    have h4 : 4 ≤ (p ^ e) ^ 2 := by nlinarith
    calc 4 * (p ^ e) ^ 2 * (e * (p ^ e - 1)) ≤ (p ^ e) ^ 2 * (p ^ e) ^ 2 * (p ^ e * p ^ e) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ h4) (Nat.mul_le_mul he_lt_q.le (Nat.sub_le _ 1))
      _ = (p ^ e) ^ 6 := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro he2
    have hq4 : 4 ≤ p ^ e := calc 4 = 2 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp2 2
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he2
    have h2e : 2 * e ≤ p ^ e := (h2e_aux e he2).trans (Nat.pow_le_pow_left hp2 e)
    have hbase : 4 * (p ^ e) ^ 2 * (e * (p ^ e - 1)) * (p ^ e - 1) < 2 * (p ^ e) ^ 5 := by
      calc 4 * (p ^ e) ^ 2 * (e * (p ^ e - 1)) * (p ^ e - 1)
          = 2 * (2 * e) * (p ^ e) ^ 2 * (p ^ e - 1) * (p ^ e - 1) := by ring
        _ ≤ 2 * (p ^ e) * (p ^ e) ^ 2 * (p ^ e - 1) * (p ^ e - 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h2e)))
        _ < 2 * (p ^ e) * (p ^ e) ^ 2 * (p ^ e) * (p ^ e) := by
            have : (p ^ e - 1) * (p ^ e - 1) < p ^ e * p ^ e :=
              Nat.mul_lt_mul_of_lt_of_le (by omega) (Nat.sub_le _ 1) (by omega)
            have hpos : 0 < 2 * p ^ e * (p ^ e) ^ 2 := by positivity
            nlinarith
        _ = 2 * (p ^ e) ^ 5 := by ring
    calc (4 * (p ^ e) ^ 2 * (e * (p ^ e - 1)) * (p ^ e - 1)) ^ 2 < (2 * (p ^ e) ^ 5) ^ 2 :=
          Nat.pow_lt_pow_left hbase (by norm_num)
      _ = 4 * (p ^ e) ^ 10 := by ring
      _ ≤ (p ^ e) ^ 11 := by rw [show (11 : ℕ) = 1 + 10 by norm_num, pow_add, pow_one]; exact Nat.mul_le_mul_right _ hq4
      _ < (p ^ e) ^ a0 := Nat.pow_lt_pow_right (by omega) (by omega)
  · intro he1; subst he1; rw [pow_one, one_mul]
    rcases eq_or_lt_of_le hp2 with rfl | hp3
    · have h1 : 4 * 2 ^ 2 * (2 - 1) * ((2 - 1) * ((a0 + 2) * (a0 + 2))) = 16 * (a0 + 2) ^ 2 := by ring
      rw [h1]
      have haux : ∀ n : ℕ, 14 ≤ n → 16 * (n + 2) ^ 2 < 2 ^ n := fun n hn => by
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          rw [pow_succ 2 m]
          have : 16 * (m + 1 + 2) ^ 2 ≤ 2 * (16 * (m + 2) ^ 2) := by nlinarith
          omega
      exact haux a0 ha0
    · have h16 : 4 * (a0 + 2) ^ 2 < 3 ^ (a0 - 4) := by
        have haux : ∀ n : ℕ, 14 ≤ n → 4 * (n + 2) ^ 2 < 3 ^ (n - 4) := fun n hn => by
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ m hm ih =>
            rw [show m + 1 - 4 = (m - 4) + 1 by omega, pow_succ 3 (m - 4)]
            have : 4 * (m + 1 + 2) ^ 2 ≤ 3 * (4 * (m + 2) ^ 2) := by nlinarith
            omega
        exact haux a0 ha0
      calc 4 * p ^ 2 * (p - 1) * ((p - 1) * ((a0 + 2) * (a0 + 2)))
          = (4 * (a0 + 2) ^ 2) * (p ^ 2 * (p - 1) * (p - 1)) := by ring
        _ ≤ (4 * (a0 + 2) ^ 2) * p ^ 4 := by
            apply Nat.mul_le_mul_left
            have : (p - 1) * (p - 1) ≤ p * p := Nat.mul_le_mul (Nat.sub_le _ 1) (Nat.sub_le _ 1)
            nlinarith
        _ < p ^ (a0 - 4) * p ^ 4 :=
            Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le h16 (Nat.pow_le_pow_left hp3 _)) (by positivity)
        _ = p ^ a0 := by rw [← pow_add, show a0 - 4 + 4 = a0 by omega]
  · rcases eq_or_lt_of_le he with rfl | he2
    · rw [pow_one, one_mul]
      have h4a : 4 * a0 < 2 ^ (a0 - 4) := by
        have haux : ∀ n : ℕ, 14 ≤ n → 4 * n < 2 ^ (n - 4) := fun n hn => by
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ m hm ih => rw [show m + 1 - 4 = (m - 4) + 1 by omega, pow_succ]; omega
        exact haux a0 ha0
      calc 4 * p ^ 2 * (p - 1) * (a0 * (p - 1))
          = (4 * a0) * (p ^ 2 * ((p - 1) * (p - 1))) := by ring
        _ ≤ (4 * a0) * p ^ 4 := by
            calc (4 * a0) * (p ^ 2 * ((p - 1) * (p - 1)))
                ≤ (4 * a0) * (p ^ 2 * (p * p)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.sub_le _ 1) (Nat.sub_le _ 1)))
              _ = (4 * a0) * p ^ 4 := by ring
        _ < p ^ (a0 - 4) * p ^ 4 :=
            Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le h4a (Nat.pow_le_pow_left hp2 _)) (by positivity)
        _ = p ^ a0 := by rw [← pow_add, show a0 - 4 + 4 = a0 by omega]
    · have hq4 : 4 ≤ p ^ e := calc 4 = 2 ^ 2 := by norm_num
        _ ≤ p ^ 2 := Nat.pow_le_pow_left hp2 2
        _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he2
      have ha_lt : a0 < 4 ^ (a0 - 7) := by
        have haux : ∀ n : ℕ, 14 ≤ n → n < 4 ^ (n - 7) := fun n hn => by
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ m hm ih => rw [show m + 1 - 7 = (m - 7) + 1 by omega, pow_succ]; omega
        exact haux a0 ha0
      calc 4 * (p ^ e) ^ 2 * (e * (p ^ e - 1)) * (a0 * (p ^ e - 1))
          ≤ (p ^ e) ^ 6 * (a0 * (p ^ e)) := Nat.mul_le_mul hI_le (Nat.mul_le_mul_left a0 (Nat.sub_le _ 1))
        _ = a0 * (p ^ e) ^ 7 := by ring
        _ < (p ^ e) ^ (a0 - 7) * (p ^ e) ^ 7 :=
            Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le ha_lt (Nat.pow_le_pow_left hq4 _)) (by positivity)
        _ = (p ^ e) ^ a0 := by rw [← pow_add, show a0 - 7 + 7 = a0 by omega]
  · suffices hlt : 4 * (p ^ e) ^ 2 * (e * (p ^ e - 1)) * ((a0 / 2) * (p ^ e) ^ (a0 / 2)) < (p ^ e) ^ a0 from hlt.le
    rcases eq_or_lt_of_le he with rfl | he2
    · rw [pow_one, one_mul]
      rcases eq_or_lt_of_le hp2 with rfl | hp3
      · have h1 : 4 * 2 ^ 2 * (2 - 1) * ((a0 / 2) * 2 ^ (a0 / 2)) = 16 * (a0 / 2) * 2 ^ (a0 / 2) := by ring
        rw [h1]
        have hlt : 16 * (a0 / 2) < 2 ^ (a0 - a0 / 2) := by
          have haux : ∀ k : ℕ, 7 ≤ k → 16 * k < 2 ^ k := fun k hk => by
            induction k, hk using Nat.le_induction with
            | base => norm_num
            | succ m hm ih => rw [pow_succ]; omega
          exact lt_of_lt_of_le (haux (a0 / 2) (by omega)) (Nat.pow_le_pow_right (by norm_num) (by omega))
        calc 16 * (a0 / 2) * 2 ^ (a0 / 2) < 2 ^ (a0 - a0 / 2) * 2 ^ (a0 / 2) :=
              Nat.mul_lt_mul_of_pos_right hlt (by positivity)
          _ = 2 ^ a0 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      · have hlt : 4 * (a0 / 2) < 3 ^ (a0 - a0 / 2 - 3) := by
          have haux : ∀ k : ℕ, 7 ≤ k → 4 * k < 3 ^ (k - 3) := fun k hk => by
            induction k, hk using Nat.le_induction with
            | base => norm_num
            | succ m hm ih => rw [show m + 1 - 3 = (m - 3) + 1 by omega, pow_succ]; omega
          exact lt_of_lt_of_le (haux (a0 / 2) (by omega)) (Nat.pow_le_pow_right (by norm_num) (by omega))
        calc 4 * p ^ 2 * (p - 1) * ((a0 / 2) * p ^ (a0 / 2))
            = (4 * (a0 / 2)) * (p ^ 2 * (p - 1) * p ^ (a0 / 2)) := by ring
          _ ≤ (4 * (a0 / 2)) * p ^ (a0 / 2 + 3) := by
              calc (4 * (a0 / 2)) * (p ^ 2 * (p - 1) * p ^ (a0 / 2))
                  ≤ (4 * (a0 / 2)) * (p ^ 2 * p * p ^ (a0 / 2)) :=
                    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ 1)))
                _ = (4 * (a0 / 2)) * p ^ (a0 / 2 + 3) := by rw [pow_add]; ring
          _ < p ^ (a0 - a0 / 2 - 3) * p ^ (a0 / 2 + 3) :=
              Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le hlt (Nat.pow_le_pow_left hp3 _)) (by positivity)
          _ = p ^ a0 := by rw [← pow_add, show a0 - a0 / 2 - 3 + (a0 / 2 + 3) = a0 by omega]
    · have hq4 : 4 ≤ p ^ e := calc 4 = 2 ^ 2 := by norm_num
        _ ≤ p ^ 2 := Nat.pow_le_pow_left hp2 2
        _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he2
      have h2e : 2 * e ≤ p ^ e := (h2e_aux e he2).trans (Nat.pow_le_pow_left hp2 e)
      have hlt : 2 * (a0 / 2) < 4 ^ (a0 - a0 / 2 - 4) := by
        have haux : ∀ k : ℕ, 7 ≤ k → 2 * k < 4 ^ (k - 4) := fun k hk => by
          induction k, hk using Nat.le_induction with
          | base => norm_num
          | succ m hm ih => rw [show m + 1 - 4 = (m - 4) + 1 by omega, pow_succ]; omega
        exact lt_of_lt_of_le (haux (a0 / 2) (by omega)) (Nat.pow_le_pow_right (by norm_num) (by omega))
      calc 4 * (p ^ e) ^ 2 * (e * (p ^ e - 1)) * ((a0 / 2) * (p ^ e) ^ (a0 / 2))
          ≤ (2 * (a0 / 2)) * (p ^ e) ^ (a0 / 2 + 4) := by
            have h1 : 4 * (p ^ e) ^ 2 * (e * (p ^ e - 1)) ≤ 2 * (p ^ e) ^ 4 := by
              calc 4 * (p ^ e) ^ 2 * (e * (p ^ e - 1)) = 2 * (2 * e) * (p ^ e) ^ 2 * (p ^ e - 1) := by ring
                _ ≤ 2 * (p ^ e) * (p ^ e) ^ 2 * (p ^ e) :=
                    Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h2e)) (Nat.sub_le _ 1)
                _ = 2 * (p ^ e) ^ 4 := by ring
            calc 4 * (p ^ e) ^ 2 * (e * (p ^ e - 1)) * ((a0 / 2) * (p ^ e) ^ (a0 / 2))
                ≤ (2 * (p ^ e) ^ 4) * ((a0 / 2) * (p ^ e) ^ (a0 / 2)) := Nat.mul_le_mul_right _ h1
              _ = (2 * (a0 / 2)) * (p ^ e) ^ (a0 / 2 + 4) := by rw [pow_add]; ring
        _ < (p ^ e) ^ (a0 - a0 / 2 - 4) * (p ^ e) ^ (a0 / 2 + 4) :=
            Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le hlt (Nat.pow_le_pow_left hq4 _)) (by positivity)
        _ = (p ^ e) ^ a0 := by rw [← pow_add, show a0 - a0 / 2 - 4 + (a0 / 2 + 4) = a0 by omega]
  · calc 4 * (p ^ e) ^ 2 * (e * (p ^ e - 1)) * (p ^ e) ^ (a0 / 2)
        ≤ (p ^ e) ^ 6 * (p ^ e) ^ (a0 / 2) := Nat.mul_le_mul_right _ hI_le
      _ = (p ^ e) ^ (6 + a0 / 2) := (pow_add _ _ _).symm
      _ ≤ (p ^ e) ^ a0 := Nat.pow_le_pow_right (by omega) (by omega)

theorem vtrans_unitary_bounds {p f a0 I : ℕ} (hp2 : 2 ≤ p) (hf1 : 1 ≤ f) (ha0 : 14 ≤ a0)
    (hI : I ≤ (2 * f) * (p ^ (2 * f) - 1) ^ 2) :
    (2 ≤ 2 * f → (4 * (p ^ (2 * f)) ^ 2 * I * (p ^ (2 * f) - 1)) ^ 2 < (p ^ (2 * f)) ^ a0) ∧
    4 * (p ^ (2 * f)) ^ 2 * I * (a0 * (p ^ (2 * f) - 1)) < (p ^ (2 * f)) ^ a0 ∧
    4 * (p ^ (2 * f)) ^ 2 * I * ((a0 / 2) * (p ^ (2 * f)) ^ (a0 / 2)) ≤ (p ^ (2 * f)) ^ a0 ∧
    4 * (p ^ (2 * f)) ^ 2 * I * (p ^ (2 * f)) ^ (a0 / 2) ≤ (p ^ (2 * f)) ^ a0 := by
  have hq4 : 4 ≤ p ^ (2 * f) := calc 4 = 2 ^ 2 := by norm_num
    _ ≤ p ^ 2 := Nat.pow_le_pow_left hp2 2
    _ ≤ p ^ (2 * f) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2e : 2 * (2 * f) ≤ p ^ (2 * f) := by
    have haux : ∀ n : ℕ, 2 ≤ n → 2 * n ≤ 2 ^ n := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ m hm ih => rw [pow_succ]; omega
    exact (haux (2 * f) (by omega)).trans (Nat.pow_le_pow_left hp2 _)
  have hI_le : 4 * (p ^ (2 * f)) ^ 2 * I ≤ 2 * (p ^ (2 * f)) ^ 5 := by
    calc 4 * (p ^ (2 * f)) ^ 2 * I ≤ 4 * (p ^ (2 * f)) ^ 2 * ((2 * f) * (p ^ (2 * f) - 1) ^ 2) :=
          Nat.mul_le_mul_left _ hI
      _ = 2 * (2 * (2 * f)) * (p ^ (2 * f)) ^ 2 * (p ^ (2 * f) - 1) ^ 2 := by ring
      _ ≤ 2 * (p ^ (2 * f)) * (p ^ (2 * f)) ^ 2 * (p ^ (2 * f)) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h2e))
            (Nat.pow_le_pow_left (Nat.sub_le _ 1) 2)
      _ = 2 * (p ^ (2 * f)) ^ 5 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _
    have hbase : 4 * (p ^ (2 * f)) ^ 2 * I * (p ^ (2 * f) - 1) < 2 * (p ^ (2 * f)) ^ 6 := by
      calc 4 * (p ^ (2 * f)) ^ 2 * I * (p ^ (2 * f) - 1)
          ≤ (2 * (p ^ (2 * f)) ^ 5) * (p ^ (2 * f) - 1) := Nat.mul_le_mul_right _ hI_le
        _ < (2 * (p ^ (2 * f)) ^ 5) * (p ^ (2 * f)) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
        _ = 2 * (p ^ (2 * f)) ^ 6 := by ring
    calc (4 * (p ^ (2 * f)) ^ 2 * I * (p ^ (2 * f) - 1)) ^ 2 < (2 * (p ^ (2 * f)) ^ 6) ^ 2 :=
          Nat.pow_lt_pow_left hbase (by norm_num)
      _ = 4 * (p ^ (2 * f)) ^ 12 := by ring
      _ ≤ (p ^ (2 * f)) ^ 13 := by
          rw [show (13 : ℕ) = 1 + 12 by norm_num, pow_add, pow_one]; exact Nat.mul_le_mul_right _ hq4
      _ < (p ^ (2 * f)) ^ a0 := Nat.pow_lt_pow_right (by omega) (by omega)
  · have h2a : 2 * a0 < 4 ^ (a0 - 6) := by
      have haux : ∀ n : ℕ, 14 ≤ n → 2 * n < 4 ^ (n - 6) := fun n hn => by
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ m hm ih => rw [show m + 1 - 6 = (m - 6) + 1 by omega, pow_succ]; omega
      exact haux a0 ha0
    calc 4 * (p ^ (2 * f)) ^ 2 * I * (a0 * (p ^ (2 * f) - 1))
        ≤ (2 * (p ^ (2 * f)) ^ 5) * (a0 * (p ^ (2 * f))) :=
          Nat.mul_le_mul hI_le (Nat.mul_le_mul_left a0 (Nat.sub_le _ 1))
      _ = (2 * a0) * (p ^ (2 * f)) ^ 6 := by ring
      _ < (p ^ (2 * f)) ^ (a0 - 6) * (p ^ (2 * f)) ^ 6 :=
          Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le h2a (Nat.pow_le_pow_left hq4 _)) (by positivity)
      _ = (p ^ (2 * f)) ^ a0 := by rw [← pow_add, show a0 - 6 + 6 = a0 by omega]
  · have hlt : 2 * (a0 / 2) < 4 ^ (a0 - a0 / 2 - 5) := by
      have haux : ∀ k : ℕ, 7 ≤ k → 2 * k < 4 ^ (k - 5) := fun k hk => by
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ m hm ih => rw [show m + 1 - 5 = (m - 5) + 1 by omega, pow_succ]; omega
      exact lt_of_lt_of_le (haux (a0 / 2) (by omega)) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hlt2 : 4 * (p ^ (2 * f)) ^ 2 * I * ((a0 / 2) * (p ^ (2 * f)) ^ (a0 / 2)) < (p ^ (2 * f)) ^ a0 := by
      calc 4 * (p ^ (2 * f)) ^ 2 * I * ((a0 / 2) * (p ^ (2 * f)) ^ (a0 / 2))
          ≤ (2 * (p ^ (2 * f)) ^ 5) * ((a0 / 2) * (p ^ (2 * f)) ^ (a0 / 2)) := Nat.mul_le_mul_right _ hI_le
        _ = (2 * (a0 / 2)) * (p ^ (2 * f)) ^ (a0 / 2 + 5) := by rw [pow_add]; ring
        _ < (p ^ (2 * f)) ^ (a0 - a0 / 2 - 5) * (p ^ (2 * f)) ^ (a0 / 2 + 5) :=
            Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le hlt (Nat.pow_le_pow_left hq4 _)) (by positivity)
        _ = (p ^ (2 * f)) ^ a0 := by rw [← pow_add, show a0 - a0 / 2 - 5 + (a0 / 2 + 5) = a0 by omega]
    exact hlt2.le
  · calc 4 * (p ^ (2 * f)) ^ 2 * I * (p ^ (2 * f)) ^ (a0 / 2)
        ≤ (2 * (p ^ (2 * f)) ^ 5) * (p ^ (2 * f)) ^ (a0 / 2) := Nat.mul_le_mul_right _ hI_le
      _ ≤ (p ^ (2 * f)) ^ 6 * (p ^ (2 * f)) ^ (a0 / 2) := by
          have : 2 * (p ^ (2 * f)) ^ 5 ≤ (p ^ (2 * f)) ^ 6 := by
            rw [show (6 : ℕ) = 1 + 5 by norm_num, pow_add, pow_one]; exact Nat.mul_le_mul_right _ (by omega)
          exact Nat.mul_le_mul_right _ this
      _ = (p ^ (2 * f)) ^ (6 + a0 / 2) := (pow_add _ _ _).symm
      _ ≤ (p ^ (2 * f)) ^ a0 := Nat.pow_le_pow_right (by omega) (by omega)

/-! #### Shared `N₀ = N ⊓ G₀` eliminators (`C₂, C₃, C₄, C₅, C₆, C₇, S`) -/

theorem vtrans_kill_N0_common (hPrimLit : PrimitiveLiterature)
    {p e a0 : ℕ} [Fact p.Prime] (he : 1 ≤ e) (ha0 : 14 ≤ a0)
    {G₀ H N : Subgroup (Perm (Fin a0 → GaloisField p e))}
    (hH_GL : H ≤ GammaL (GaloisField p e) (Fin a0 → GaloisField p e))
    (hG0_le_H : G₀ ≤ H)
    (hcardG0_gt : (p ^ e) ^ (7 * a0) < Nat.card G₀)
    (horb : ∀ v : Fin a0 → GaloisField p e, v ≠ 0 →
      (p ^ e) ^ a0 ≤ 4 * (p ^ e) ^ 2 * Nat.card (MulAction.orbit G₀ v))
    (I_idx : ℕ) (φ_idx : H → Fin I_idx)
    (hNH : N ≤ H) (hφ : ∀ g₁ g₂ : H, φ_idx g₁ = φ_idx g₂ → (g₁⁻¹ * g₂).1 ∈ N)
    (hNidx : Nat.card N = (p ^ e) ^ a0 * Nat.card (N ⊓ G₀ : Subgroup (Perm (Fin a0 → GaloisField p e))))
    (hNge : (p ^ e) ^ (a0 * (a0 - 2) / 2) ≤ 4 * Nat.card N)
    (hC5b : 2 ≤ e → (4 * (p ^ e) ^ 2 * I_idx * (p ^ e - 1)) ^ 2 < (p ^ e) ^ a0)
    (hSb : e = 1 → 4 * (p ^ e) ^ 2 * I_idx * ((p - 1) * ((a0 + 2) * (a0 + 2))) < p ^ a0)
    (hC2a : (4 * (p ^ e) ^ 2 * I_idx) * (a0 * (p ^ e - 1)) < (p ^ e) ^ a0)
    (hC2b : (4 * (p ^ e) ^ 2 * I_idx) * ((a0 / 2) * (p ^ e) ^ (a0 / 2)) ≤ (p ^ e) ^ a0)
    (hC1b : (4 * (p ^ e) ^ 2 * I_idx) * (p ^ e) ^ (a0 / 2) ≤ (p ^ e) ^ a0) :
    let K := GaloisField p e
    let N₀ := N ⊓ G₀
    (∀ v : Fin a0 → K, v ≠ 0 → (p ^ e) ^ a0 ≤ (4 * (p ^ e) ^ 2 * I_idx) * Nat.card (MulAction.orbit N₀ v)) ∧
    ¬ IsAschbacherC2 (K := K) N₀ ∧ ¬ IsAschbacherC4 (K := K) N₀ ∧ ¬ IsAschbacherC5 (K := K) N₀ ∧
    ¬ IsAschbacherC6 p (K := K) a0 N₀ ∧ ¬ IsAschbacherC7 (K := K) a0 N₀ ∧
    (∀ M_S : Subgroup (Perm (Fin a0 → K)), N₀ ≤ M_S → ¬ IsAschbacherClassS p e a0 M_S) := by
  let K := GaloisField p e; let V := Fin a0 → K; let N₀ := N ⊓ G₀
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ p ^ e := calc 2 ≤ p ^ 1 := by simpa using hp2
    _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  have he_lt_q : e < p ^ e := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp2 e)
  have hN0_GL : N₀ ≤ GammaL K V := inf_le_left.trans (hNH.trans hH_GL)
  have hN0_orb : ∀ v : V, v ≠ 0 → (p ^ e) ^ a0 ≤ (4 * (p ^ e) ^ 2 * I_idx) * Nat.card (MulAction.orbit N₀ v) := by
    intro v hv
    have horbN := orbit_card_le_mul_of_witness (A := N) (B := H) (C := G₀) hNH φ_idx hφ v
    rw [Nat.card_eq_fintype_card (α := Fin I_idx), Fintype.card_fin] at horbN
    rw [inf_eq_right.2 hG0_le_H] at horbN
    calc (p ^ e) ^ a0 ≤ 4 * (p ^ e) ^ 2 * Nat.card (MulAction.orbit G₀ v) := horb v hv
      _ ≤ 4 * (p ^ e) ^ 2 * (I_idx * Nat.card (MulAction.orbit N₀ v)) := Nat.mul_le_mul_left _ horbN
      _ = (4 * (p ^ e) ^ 2 * I_idx) * Nat.card (MulAction.orbit N₀ v) := by ring
  have hN0_card6 : (p ^ e) ^ (6 * a0) < Nat.card N₀ := by
    have hG0_le : Nat.card G₀ ≤ I_idx * Nat.card N₀ := by
      have h := card_le_mul_of_witness (H ⊓ G₀) (N ⊓ G₀) (inf_le_inf_right G₀ hNH)
        (fun g => φ_idx ⟨g.1, g.2.1⟩) fun g₁ g₂ heq =>
          ⟨hφ ⟨g₁.1, g₁.2.1⟩ ⟨g₂.1, g₂.2.1⟩ heq, G₀.mul_mem (G₀.inv_mem g₁.2.2) g₂.2.2⟩
      rw [inf_eq_right.2 hG0_le_H, Nat.card_eq_fintype_card (α := Fin I_idx), Fintype.card_fin] at h
      exact h
    have hI_lt : I_idx < (p ^ e) ^ a0 := by
      have h2 : 2 ≤ 4 * (p ^ e) ^ 2 * (p ^ e) ^ (a0 / 2) := by
        have hpos1 : 1 ≤ (p ^ e) ^ 2 * (p ^ e) ^ (a0 / 2) :=
          Nat.mul_pos (pow_pos (by omega) 2) (pow_pos (by omega) (a0 / 2))
        calc 2 ≤ 4 * 1 := by norm_num
          _ ≤ 4 * ((p ^ e) ^ 2 * (p ^ e) ^ (a0 / 2)) := Nat.mul_le_mul_left 4 hpos1
          _ = 4 * (p ^ e) ^ 2 * (p ^ e) ^ (a0 / 2) := by ring
      by_cases hI0 : I_idx = 0
      · rw [hI0]; positivity
      · have : 2 * I_idx ≤ (p ^ e) ^ a0 := calc
          2 * I_idx ≤ (4 * (p ^ e) ^ 2 * (p ^ e) ^ (a0 / 2)) * I_idx := Nat.mul_le_mul_right _ h2
          _ = 4 * (p ^ e) ^ 2 * I_idx * (p ^ e) ^ (a0 / 2) := by ring
          _ ≤ (p ^ e) ^ a0 := hC1b
        omega
    have hmul : (p ^ e) ^ a0 * (p ^ e) ^ (6 * a0) < (p ^ e) ^ a0 * Nat.card N₀ := by
      calc (p ^ e) ^ a0 * (p ^ e) ^ (6 * a0) = (p ^ e) ^ (7 * a0) := by rw [← pow_add]; congr 1; omega
        _ < Nat.card G₀ := hcardG0_gt
        _ ≤ I_idx * Nat.card N₀ := hG0_le
        _ ≤ (p ^ e) ^ a0 * Nat.card N₀ := Nat.mul_le_mul_right _ hI_lt.le
    exact Nat.lt_of_mul_lt_mul_left hmul
  refine ⟨hN0_orb, not_C2_of_orbit he hN0_orb hC2a hC2b, ?_, not_C5_of_orbit he (by omega) hN0_orb hC5b,
    not_C6_of_card he ha0 hN0_GL hN0_card6, not_C7_of_card he ha0 hN0_GL hN0_card6,
    fun M_S hNM hS => not_ClassS_of_card_and_orbit hPrimLit.liebeckClassS he ha0 hNM hS hN0_card6 hN0_orb hSb⟩
  intro hC4
  have h4le := card_le_of_isAschbacherC4 he hN0_GL hC4
  have h4e : 4 * e < (p ^ e) ^ 3 := by
    have : 4 ≤ (p ^ e) ^ 2 := by nlinarith
    calc 4 * e < 4 * p ^ e := Nat.mul_lt_mul_of_pos_left he_lt_q (by norm_num)
      _ ≤ (p ^ e) ^ 2 * p ^ e := Nat.mul_le_mul_right _ this
      _ = (p ^ e) ^ 3 := by ring
  have hexp : 3 + (4 + (a0 / 2) ^ 2) + a0 ≤ a0 * (a0 - 2) / 2 := by
    set m := a0 - 2
    have hm : a0 = m + 2 := by omega
    have h2m : a0 * m ≤ 2 * (a0 * m / 2) + 1 := by omega
    have hhalf : 2 * (a0 / 2) ≤ a0 := by omega
    have hsq : 4 * (a0 / 2) ^ 2 ≤ a0 * a0 := by
      calc 4 * (a0 / 2) ^ 2 = (2 * (a0 / 2)) * (2 * (a0 / 2)) := by ring
        _ ≤ a0 * a0 := Nat.mul_le_mul hhalf hhalf
    suffices 4 * (3 + (4 + (a0 / 2) ^ 2) + a0) ≤ 4 * (a0 * m / 2) by omega
    nlinarith
  have hlt : 4 * Nat.card N < (p ^ e) ^ (a0 * (a0 - 2) / 2) := by
    rw [hNidx]
    calc 4 * ((p ^ e) ^ a0 * Nat.card N₀)
        ≤ 4 * ((p ^ e) ^ a0 * (e * (p ^ e) ^ (4 + (a0 / 2) ^ 2))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h4le)
      _ = (4 * e) * ((p ^ e) ^ (4 + (a0 / 2) ^ 2) * (p ^ e) ^ a0) := by ring
      _ < (p ^ e) ^ 3 * ((p ^ e) ^ (4 + (a0 / 2) ^ 2) * (p ^ e) ^ a0) := Nat.mul_lt_mul_of_pos_right h4e (by positivity)
      _ = (p ^ e) ^ (3 + (4 + (a0 / 2) ^ 2) + a0) := by rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ (p ^ e) ^ (a0 * (a0 - 2) / 2) := Nat.pow_le_pow_right (by omega) hexp
  omega

/-- Eliminates `C₃` (over a degree-`r` field extension `K'/K`) for `N₀ = N ⊓ G₀` from cardinality. -/
theorem vtrans_kill_C3_N0 {p e a0 r : ℕ} [Fact p.Prime] (he : 1 ≤ e) (ha0 : 14 ≤ a0)
    {N N₀ : Subgroup (Perm (Fin a0 → GaloisField p e))}
    (hNidx : Nat.card N = (p ^ e) ^ a0 * Nat.card N₀)
    (hNge : (p ^ e) ^ (a0 * (a0 - 2) / 2) ≤ 4 * Nat.card N)
    (K' : Type) [Field K'] [Finite K'] [Algebra (GaloisField p e) K']
    [Module K' (Fin a0 → GaloisField p e)] [IsScalarTower (GaloisField p e) K' (Fin a0 → GaloisField p e)]
    (hr : r.Prime) (hfin : Module.finrank (GaloisField p e) K' = r)
    (hClass :
      (∃ Q' : QuadraticForm K' (Fin a0 → GaloisField p e),
        (QuadraticMap.polarBilin Q').Nondegenerate ∧ N₀ ≤ GammaOV K' (Fin a0 → GaloisField p e) Q') ∨
      (∃ (σ' : K' ≃+* K') (B' : (Fin a0 → GaloisField p e) → (Fin a0 → GaloisField p e) → K'),
        IsHermitianForm σ' B' ∧ N₀ ≤ GammaUV K' (Fin a0 → GaloisField p e) B') ∨
      (∃ B' : LinearMap.BilinForm K' (Fin a0 → GaloisField p e),
        B'.IsAlt ∧ B'.Nondegenerate ∧ N₀ ≤ GammaSp K' (Fin a0 → GaloisField p e) B')) : False := by
  let K := GaloisField p e; let V := Fin a0 → K
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype K' := Fintype.ofFinite K'
  have hcardK : Fintype.card K = p ^ e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e (by omega)]
  have hcardK' : Fintype.card K' = (p ^ e) ^ r := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := K) (V := K'), hfin,
      Nat.card_eq_fintype_card, hcardK]
  have hcardAut' : Nat.card (K' ≃+* K') = e * r := by
    have hchar : CharP K' p := charP_of_injective_algebraMap (algebraMap K K').injective p
    let _ : Algebra (ZMod p) K' := ZMod.algebra K' p
    have hsc : IsScalarTower (ZMod p) K K' := IsScalarTower.of_algebraMap_eq fun z => by
      have : (algebraMap K K').comp (algebraMap (ZMod p) K) = algebraMap (ZMod p) K' := Subsingleton.elim _ _
      exact (RingHom.congr_fun this z).symm
    rw [card_ringAut K' p, ← Module.finrank_mul_finrank (ZMod p) K K']
    change Module.finrank (ZMod p) (GaloisField p e) * Module.finrank (GaloisField p e) K' = e * r
    rw [GaloisField.finrank p (by omega : e ≠ 0), hfin]
  have hmul_dim : r * Module.finrank K' V = a0 := by
    have := Module.finrank_mul_finrank K K' V; rwa [hfin, Module.finrank_fin_fun] at this
  have hrdvd : r ∣ a0 := ⟨Module.finrank K' V, hmul_dim.symm⟩
  have hd'_eq : Module.finrank K' V = a0 / r := by
    calc Module.finrank K' V = r * Module.finrank K' V / r := (Nat.mul_div_cancel_left _ hr.pos).symm
      _ = a0 / r := by rw [hmul_dim]
  have hN0_le : Nat.card N₀ ≤ e * r * ((p ^ e) ^ r - 1) * ((p ^ e) ^ r) ^ ((a0 / r) * (a0 / r + 1) / 2) := by
    rcases hClass with ⟨Q', hQ'n, hGam⟩ | ⟨σ', B', hB', hGam⟩ | ⟨B', hB'a, hB'n, hGam⟩
    · have h1 := card_GammaOV_any_le Q' hQ'n; rw [hcardAut', hcardK', hd'_eq] at h1
      exact (Nat.card_le_card_of_injective (fun g : N₀ => (⟨g.1, hGam g.2⟩ : GammaOV K' V Q'))
        fun _ _ h => Subtype.ext (Subtype.mk.inj h)).trans h1
    · have h1 := card_GammaUV_any_le hB'; rw [hcardAut', hcardK', hd'_eq] at h1
      exact (Nat.card_le_card_of_injective (fun g : N₀ => (⟨g.1, hGam g.2⟩ : GammaUV K' V B'))
        fun _ _ h => Subtype.ext (Subtype.mk.inj h)).trans h1
    · have h1 := card_GammaSp_any_le B' hB'a hB'n; rw [hcardAut', hcardK', hd'_eq] at h1
      exact (Nat.card_le_card_of_injective (fun g : N₀ => (⟨g.1, hGam g.2⟩ : GammaSp K' V B'))
        fun _ _ h => Subtype.ext (Subtype.mk.inj h)).trans h1
  have hlt := c3_order_lt_classical_div_qa0 (p := p) he ha0 hr.two_le hrdvd
  have h1 : 4 * Nat.card N ≤ 4 * (e * r * ((p ^ e) ^ r - 1) *
      ((p ^ e) ^ r) ^ ((a0 / r) * (a0 / r + 1) / 2)) * (p ^ e) ^ a0 := by
    rw [hNidx]
    calc 4 * ((p ^ e) ^ a0 * Nat.card N₀) = 4 * Nat.card N₀ * (p ^ e) ^ a0 := by ring
      _ ≤ 4 * (e * r * ((p ^ e) ^ r - 1) * ((p ^ e) ^ r) ^ ((a0 / r) * (a0 / r + 1) / 2)) * (p ^ e) ^ a0 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hN0_le)
  omega

/-! #### Classical `C₈` case eliminators for `H ≤ ΓO`, `H ≤ ΓSp`, and `H ≤ ΓU` -/

theorem vtrans_kill_H_GammaOV (hPrimLit : PrimitiveLiterature)
    {p e a0 : ℕ} [Fact p.Prime] [Fintype (GaloisField p e)] (he : 1 ≤ e) (ha0 : 14 ≤ a0) (he1_ha15 : e = 1 → 15 ≤ a0)
    {G' G₀ H : Subgroup (Perm (Fin a0 → GaloisField p e))}
    (hH_GL : H ≤ GammaL (GaloisField p e) (Fin a0 → GaloisField p e))
    (hG0_le_H : G₀ ≤ H)
    (hcardG0_gt : (p ^ e) ^ (7 * a0) < Nat.card G₀)
    (horb : ∀ v : Fin a0 → GaloisField p e, v ≠ 0 →
      (p ^ e) ^ a0 ≤ 4 * (p ^ e) ^ 2 * Nat.card (MulAction.orbit G₀ v))
    (hcstar : ∀ x y z : Fin a0 → GaloisField p e, x ≠ y → x ≠ z → y ≠ z →
      ({x, y, z} : Finset (Fin a0 → GaloisField p e)) ∈ Geometry.Cstar G' →
      AffOnLine (K := GaloisField p e) x y z)
    (hH_K'_implies_G' : ∀ (K' : Type) [Field K'] [Finite K'] [Algebra (GaloisField p e) K']
      [Module K' (Fin a0 → GaloisField p e)] [IsScalarTower (GaloisField p e) K' (Fin a0 → GaloisField p e)],
      H ≤ GammaL K' (Fin a0 → GaloisField p e) → G' ≤ AGammaL K' (Fin a0 → GaloisField p e))
    (hN_index : ∀ N : Subgroup (Perm (Fin a0 → GaloisField p e)), N ≤ H → (N.subgroupOf H).Normal → N ≠ ⊥ →
      Nat.card N = (p ^ e) ^ a0 * Nat.card (N ⊓ G₀ : Subgroup (Perm (Fin a0 → GaloisField p e))))
    (hnot_C1_H : ¬ IsAschbacherC1 (K := GaloisField p e) H)
    (hnot_C2_H : ¬ IsAschbacherC2 (K := GaloisField p e) H)
    (hnot_C4_H : ¬ IsAschbacherC4 (K := GaloisField p e) H)
    (hnot_C5_H : ¬ IsAschbacherC5 (K := GaloisField p e) H)
    (hnot_C6_H : ¬ IsAschbacherC6 p (K := GaloisField p e) a0 H)
    (hnot_C7_H : ¬ IsAschbacherC7 (K := GaloisField p e) a0 H)
    (hnot_S_H : ∀ M_S : Subgroup (Perm (Fin a0 → GaloisField p e)), H ≤ M_S → ¬ IsAschbacherClassS p e a0 M_S)
    (Q : QuadraticForm (GaloisField p e) (Fin a0 → GaloisField p e))
    (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hHO : H ≤ GammaOV (GaloisField p e) (Fin a0 → GaloisField p e) Q) : False := by
  let K := GaloisField p e; let V := Fin a0 → K
  have hcardK : Fintype.card K = p ^ e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e (by omega)]
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ p ^ e := calc 2 ≤ p ^ 1 := by simpa using hp2
    _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  have hOm : OmegaV K V Q ≤ H := by
    by_contra hnot
    rcases hPrimLit.aschbacher.2.2.2 p e a0 Q H he (by omega) hQnd hHO hnot with
      h1 | h2 | h3 | h4 | h5 | h6 | h7 | ⟨M_S, hHM, _, hS⟩
    · exact hnot_C1_H h1
    · exact hnot_C2_H (isAschbacherC2_of_C2Form h2)
    · rcases h3 with ⟨K', _, _, _, _, _, r, hr, hfin, _, -, -, hGam'⟩ |
        ⟨K', _, _, _, _, _, hfin, _, _, -, -, -, -, hGam'⟩
      · exact not_C3_of_AGammaL_cstar he ha0 hcstar K' hr hfin (hH_K'_implies_G' K' (hGam'.trans fun _ h => h.1))
      · exact not_C3_of_AGammaL_cstar he ha0 hcstar K' Nat.prime_two hfin
          (hH_K'_implies_G' K' (hGam'.trans fun _ h => h.1))
    · exact hnot_C4_H (isAschbacherC4_of_C4O h4)
    · exact hnot_C5_H (isAschbacherC5_of_C5O h5)
    · exact hnot_C6_H h6
    · exact hnot_C7_H h7
    · exact hnot_S_H M_S hHM hS
  have hOm_norm : ((OmegaV K V Q).subgroupOf H).Normal := by
    refine ⟨fun ⟨x, _⟩ hx ⟨g, hg⟩ => ?_⟩
    have := (normal_GammaOV_OmegaV (by omega) Q).conj_mem ⟨x, GOV_le_GammaOV Q (OmegaV_le_GOV Q hx)⟩ hx ⟨g, hHO hg⟩
    simpa [Subgroup.mem_subgroupOf] using this
  have hOm_ge : (p ^ e) ^ (a0 * (a0 - 2) / 2) ≤ 4 * Nat.card (OmegaV K V Q) := by
    have h1 := card_GOV_ge_pow hPrimLit.wittGeneral Q hQnd; rw [hcardK] at h1
    have h2 := card_GOV_index_OmegaV hPrimLit.classicalPolarTrans he (by omega) Q hQnd
    have hlag := Subgroup.index_mul_card ((OmegaV K V Q).subgroupOf (GOV K V Q))
    have hmap : Nat.card ((OmegaV K V Q).subgroupOf (GOV K V Q)) = Nat.card (OmegaV K V Q) :=
      Nat.card_congr (Equiv.ofBijective
        (fun x : (OmegaV K V Q).subgroupOf (GOV K V Q) => (⟨x.1.1, x.2⟩ : OmegaV K V Q))
        ⟨fun _ _ h => Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
         fun ⟨x, hx⟩ => ⟨⟨⟨x, OmegaV_le_GOV Q hx⟩, hx⟩, rfl⟩⟩)
    rw [hmap, h2] at hlag
    change (p ^ e) ^ (a0 * (a0 - 2) / 2) ≤ Nat.card (GOV K V Q) at h1
    split_ifs at hlag <;> omega
  have hOm_ne : OmegaV K V Q ≠ ⊥ := by
    intro hbot
    have hbot1 : Nat.card (⊥ : Subgroup (Perm V)) = 1 := Nat.card_unique
    rw [hbot, hbot1] at hOm_ge
    have : 4 < (p ^ e) ^ (a0 * (a0 - 2) / 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ < 2 ^ (a0 * (a0 - 2) / 2) := Nat.pow_lt_pow_right (by norm_num) (by
            have : 14 * 12 / 2 ≤ a0 * (a0 - 2) / 2 := Nat.div_le_div_right (Nat.mul_le_mul ha0 (by omega)); omega)
        _ ≤ (p ^ e) ^ (a0 * (a0 - 2) / 2) := Nat.pow_le_pow_left hq2 _
    omega
  have hNidx := hN_index (OmegaV K V Q) hOm hOm_norm hOm_ne
  let Qgrp := GammaOV K V Q ⧸ (OmegaV K V Q).subgroupOf (GammaOV K V Q)
  let _ : Finite Qgrp := inferInstance
  have hQgrp_le : Nat.card Qgrp ≤ (if p = 2 then 2 else 4) * e * (p ^ e - 1) := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup ((OmegaV K V Q).subgroupOf (GammaOV K V Q))
    have hmap : Nat.card ((OmegaV K V Q).subgroupOf (GammaOV K V Q)) = Nat.card (OmegaV K V Q) :=
      Nat.card_congr (Equiv.ofBijective
        (fun x : (OmegaV K V Q).subgroupOf (GammaOV K V Q) => (⟨x.1.1, x.2⟩ : OmegaV K V Q))
        ⟨fun _ _ h => Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
         fun ⟨x, hx⟩ => ⟨⟨⟨x, GOV_le_GammaOV Q (OmegaV_le_GOV Q hx)⟩, hx⟩, rfl⟩⟩)
    rw [hmap] at hlag
    split_ifs with hp_eq2
    · let _ : Finite (K ≃+* K) := Finite.of_injective _ DFunLike.coe_injective
      let φg : GammaOV K V Q → (K ≃+* K) × Kˣ := fun g =>
        (Classical.choose g.2.2, Units.mk0 (Classical.choose (Classical.choose_spec g.2.2))
          (Classical.choose_spec (Classical.choose_spec g.2.2)).1)
      have h1 := card_le_mul_of_witness (GammaOV K V Q) (GOV K V Q) (GOV_le_GammaOV Q) φg (fun g₁ g₂ h => by
        have h1 := Classical.choose_spec (Classical.choose_spec g₁.2.2)
        have h2 := Classical.choose_spec (Classical.choose_spec g₂.2.2)
        have hσ : Classical.choose g₁.2.2 = Classical.choose g₂.2.2 := congrArg Prod.fst h
        have hc : Classical.choose (Classical.choose_spec g₁.2.2) =
            Classical.choose (Classical.choose_spec g₂.2.2) := congrArg Units.val (congrArg Prod.snd h)
        obtain ⟨hc1, hs1, hq1⟩ := h1; obtain ⟨hc2, hs2, hq2⟩ := h2
        obtain ⟨_, ha1, _⟩ := g₁.2.1; obtain ⟨_, ha2, _⟩ := g₂.2.1
        have hg1_inv_add : ∀ x y, (g₁.1)⁻¹ (x + y) = (g₁.1)⁻¹ x + (g₁.1)⁻¹ y := fun x y =>
          g₁.1.injective (by rw [ha1, perm_apply_inv_self, perm_apply_inv_self, perm_apply_inv_self])
        have hg1_inv_smul : ∀ (a : K) x, (g₁.1)⁻¹ (a • x) = (Classical.choose g₁.2.2).symm a • (g₁.1)⁻¹ x := fun a x =>
          g₁.1.injective (by rw [hs1, perm_apply_inv_self, perm_apply_inv_self, RingEquiv.apply_symm_apply])
        have hg1_inv_Q : ∀ x, Q ((g₁.1)⁻¹ x) =
            (Classical.choose g₁.2.2).symm (Classical.choose (Classical.choose_spec g₁.2.2))⁻¹ *
              (Classical.choose g₁.2.2).symm (Q x) := fun x => by
          have hq' := hq1 ((g₁.1)⁻¹ x); simp only [perm_apply_inv_self] at hq'
          rw [hq', map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1, map_one, one_mul]
        let eL : V ≃ₗ[K] V :=
          { toEquiv := (g₁⁻¹ * g₂).1
            map_add' := fun x y => by change (g₁.1)⁻¹ (g₂.1 (x + y)) = (g₁.1)⁻¹ (g₂.1 x) + (g₁.1)⁻¹ (g₂.1 y); rw [ha2, hg1_inv_add]
            map_smul' := fun a x => by change (g₁.1)⁻¹ (g₂.1 (a • x)) = a • (g₁.1)⁻¹ (g₂.1 x); rw [hs2, hg1_inv_smul, ← hσ, RingEquiv.symm_apply_apply] }
        refine ⟨eL, rfl, fun x => ?_⟩
        change Q ((g₁.1)⁻¹ (g₂.1 x)) = Q x
        rw [hg1_inv_Q, hq2, map_mul, ← hc, ← hσ, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1, map_one, one_mul])
      rw [Nat.card_prod, card_ringAut_galoisField p (by omega : e ≠ 0), card_units_galoisField_eq p e he] at h1
      have h2 := card_GOV_index_OmegaV hPrimLit.classicalPolarTrans he (by omega) Q hQnd
      have hlag2 := Subgroup.index_mul_card ((OmegaV K V Q).subgroupOf (GOV K V Q))
      have hmap2 : Nat.card ((OmegaV K V Q).subgroupOf (GOV K V Q)) = Nat.card (OmegaV K V Q) :=
        Nat.card_congr (Equiv.ofBijective
          (fun x : (OmegaV K V Q).subgroupOf (GOV K V Q) => (⟨x.1.1, x.2⟩ : OmegaV K V Q))
          ⟨fun _ _ h => Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
           fun ⟨x, hx⟩ => ⟨⟨⟨x, OmegaV_le_GOV Q hx⟩, hx⟩, rfl⟩⟩)
      rw [hmap2, h2] at hlag2; simp only [hp_eq2, ↓reduceIte] at hlag2
      rw [hlag, ← hlag2] at h1
      have hmul_le : Nat.card Qgrp * Nat.card (OmegaV K V Q) ≤ 2 * e * (p ^ e - 1) * Nat.card (OmegaV K V Q) := by
        calc Nat.card Qgrp * Nat.card (OmegaV K V Q)
            ≤ e * (p ^ e - 1) * (2 * Nat.card (OmegaV K V Q)) := h1
          _ = 2 * e * (p ^ e - 1) * Nat.card (OmegaV K V Q) := by ring
      exact Nat.le_of_mul_le_mul_right hmul_le (Nat.card_pos (α := OmegaV K V Q))
    · have h1 := card_GammaOV_le_mul_OmegaV hPrimLit.classicalPolarTrans he (by omega) Q hQnd
      rw [hlag] at h1
      exact Nat.le_of_mul_le_mul_right h1 (Nat.card_pos (α := OmegaV K V Q))
  let eQ : Qgrp ≃ Fin (Nat.card Qgrp) := Finite.equivFinOfCardEq rfl
  let φ_idx : H → Fin (Nat.card Qgrp) := fun g => eQ (QuotientGroup.mk ⟨g.1, hHO g.2⟩)
  have hφ_fib : ∀ g₁ g₂ : H, φ_idx g₁ = φ_idx g₂ → (g₁⁻¹ * g₂).1 ∈ OmegaV K V Q := fun g₁ g₂ h => by
    have hq : QuotientGroup.mk (s := (OmegaV K V Q).subgroupOf (GammaOV K V Q)) ⟨g₁.1, hHO g₁.2⟩ =
        QuotientGroup.mk ⟨g₂.1, hHO g₂.2⟩ := eQ.injective h
    have hmem := QuotientGroup.eq.1 hq
    exact hmem
  obtain ⟨hC5_ok, hS_ok, hC2a_ok, hC2b_ok, hC1_ok⟩ :=
    vtrans_orth_bounds hp2 he ha0 he1_ha15 hQgrp_le
  obtain ⟨hN0_orb, hnoC2, hnoC4, hnoC5, hnoC6, hnoC7, hnoS⟩ :=
    vtrans_kill_N0_common hPrimLit he ha0 hH_GL hG0_le_H hcardG0_gt horb (Nat.card Qgrp) φ_idx hOm hφ_fib
      hNidx hOm_ge hC5_ok hS_ok hC2a_ok hC2b_ok hC1_ok
  let N₀ := OmegaV K V Q ⊓ G₀
  have hN0_not_Om : ¬ OmegaV K V Q ≤ N₀ := by
    intro hle
    have hcard_le : Nat.card (OmegaV K V Q) ≤ Nat.card N₀ :=
      Nat.card_le_card_of_injective (fun g : OmegaV K V Q => (⟨g.1, hle g.2⟩ : N₀))
        fun _ _ h => Subtype.ext (Subtype.mk.inj h)
    have hpos : 0 < Nat.card N₀ := Nat.card_pos
    have hqgt : 1 < (p ^ e) ^ a0 := Nat.one_lt_pow (by omega) (by omega)
    nlinarith
  rcases hPrimLit.aschbacher.2.2.2 p e a0 Q N₀ he (by omega) hQnd
      (inf_le_left.trans ((OmegaV_le_GOV Q).trans (GOV_le_GammaOV Q))) hN0_not_Om with
    h1 | h2 | h3 | h4 | h5 | h6 | h7 | ⟨M_S, hNM, _, hS⟩
  · exact not_C1_of_GammaOV_orbit he Q hQnd
      (inf_le_left.trans ((OmegaV_le_GOV Q).trans (GOV_le_GammaOV Q))) hN0_orb hC1_ok h1
  · exact hnoC2 (isAschbacherC2_of_C2Form h2)
  · rcases h3 with ⟨K', _, _, _, _, _, r, hr, hfin, Q', hQ'n, -, hGam⟩ |
        ⟨K', _, _, _, _, _, hfin, σ', B', -, -, hB', -, hGam⟩
    · exact vtrans_kill_C3_N0 he ha0 hNidx hOm_ge K' hr hfin (Or.inl ⟨Q', hQ'n, hGam⟩)
    · exact vtrans_kill_C3_N0 he ha0 hNidx hOm_ge K' Nat.prime_two hfin (Or.inr (Or.inl ⟨σ', B', hB', hGam⟩))
  · exact hnoC4 (isAschbacherC4_of_C4O h4)
  · exact hnoC5 (isAschbacherC5_of_C5O h5)
  · exact hnoC6 h6
  · exact hnoC7 h7
  · exact hnoS M_S hNM hS

private theorem vtrans_char2_sp_gov_contra_eq {p e a0 m : ℕ} [Fact p.Prime]
    (hp : p = 2) (ha0 : a0 = 2 * m) (he : 1 ≤ e) (hm : 2 ≤ m)
    (B : LinearMap.BilinForm (GaloisField p e) (Fin a0 → GaloisField p e))
    (hBnd : B.Nondegenerate)
    (Q' : QuadraticForm (GaloisField p e) (Fin a0 → GaloisField p e))
    (hQ'B : QuadraticMap.polarBilin Q' = B)
    (N₀ : Subgroup (Perm (Fin a0 → GaloisField p e)))
    (hN0_le_Sp : N₀ ≤ Sp (GaloisField p e) (Fin a0 → GaloisField p e) B)
    (hN0_GOV : N₀ ≤ GOV (GaloisField p e) (Fin a0 → GaloisField p e) Q')
    (hNidx : Nat.card (Sp (GaloisField p e) (Fin a0 → GaloisField p e) B) = (p ^ e) ^ a0 * Nat.card N₀) :
    False := by
  subst hp; subst ha0; subst hQ'B
  let K := GaloisField 2 e; let V := Fin (2 * m) → K
  have hdvd : ((GOV K V Q').subgroupOf (Sp K V (QuadraticMap.polarBilin Q'))).index ∣ (2 ^ e) ^ (2 * m) := by
    have hle : (N₀.subgroupOf (Sp K V (QuadraticMap.polarBilin Q'))) ≤
        ((GOV K V Q').subgroupOf (Sp K V (QuadraticMap.polarBilin Q'))) :=
      fun g hg => hN0_GOV hg
    have hsub_dvd : ((GOV K V Q').subgroupOf (Sp K V (QuadraticMap.polarBilin Q'))).index ∣
        (N₀.subgroupOf (Sp K V (QuadraticMap.polarBilin Q'))).index :=
      Subgroup.index_dvd_of_le hle
    have hN0_idx : (N₀.subgroupOf (Sp K V (QuadraticMap.polarBilin Q'))).index = (2 ^ e) ^ (2 * m) := by
      have hlag := Subgroup.index_mul_card (N₀.subgroupOf (Sp K V (QuadraticMap.polarBilin Q')))
      have hcard_sub : Nat.card (N₀.subgroupOf (Sp K V (QuadraticMap.polarBilin Q'))) = Nat.card N₀ :=
        Nat.card_congr (Equiv.ofBijective
          (fun x : N₀.subgroupOf (Sp K V (QuadraticMap.polarBilin Q')) => (⟨x.1.1, x.2⟩ : N₀))
          ⟨fun _ _ h => Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
           fun ⟨x, hx⟩ => ⟨⟨⟨x, hN0_le_Sp hx⟩, hx⟩, rfl⟩⟩)
      rw [hcard_sub, hNidx] at hlag
      exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := N₀)) hlag
    rwa [hN0_idx] at hsub_dvd
  exact char2_sp_gov_index_not_dvd_pow2 he hm Q' hBnd hdvd

theorem vtrans_kill_H_GammaSp (hPrimLit : PrimitiveLiterature)
    {p e a0 : ℕ} [Fact p.Prime] [Fintype (GaloisField p e)] (he : 1 ≤ e) (ha0 : 14 ≤ a0) (he1_ha15 : e = 1 → 15 ≤ a0)
    (hEv : Even a0)
    {G' G₀ H : Subgroup (Perm (Fin a0 → GaloisField p e))}
    (hH_GL : H ≤ GammaL (GaloisField p e) (Fin a0 → GaloisField p e))
    (hG0_le_H : G₀ ≤ H)
    (hcardG0_gt : (p ^ e) ^ (7 * a0) < Nat.card G₀)
    (horb : ∀ v : Fin a0 → GaloisField p e, v ≠ 0 →
      (p ^ e) ^ a0 ≤ 4 * (p ^ e) ^ 2 * Nat.card (MulAction.orbit G₀ v))
    (hcstar : ∀ x y z : Fin a0 → GaloisField p e, x ≠ y → x ≠ z → y ≠ z →
      ({x, y, z} : Finset (Fin a0 → GaloisField p e)) ∈ Geometry.Cstar G' →
      AffOnLine (K := GaloisField p e) x y z)
    (hH_K'_implies_G' : ∀ (K' : Type) [Field K'] [Finite K'] [Algebra (GaloisField p e) K']
      [Module K' (Fin a0 → GaloisField p e)] [IsScalarTower (GaloisField p e) K' (Fin a0 → GaloisField p e)],
      H ≤ GammaL K' (Fin a0 → GaloisField p e) → G' ≤ AGammaL K' (Fin a0 → GaloisField p e))
    (hN_index : ∀ N : Subgroup (Perm (Fin a0 → GaloisField p e)), N ≤ H → (N.subgroupOf H).Normal → N ≠ ⊥ →
      Nat.card N = (p ^ e) ^ a0 * Nat.card (N ⊓ G₀ : Subgroup (Perm (Fin a0 → GaloisField p e))))
    (hnot_C1_H : ¬ IsAschbacherC1 (K := GaloisField p e) H)
    (hnot_C2_H : ¬ IsAschbacherC2 (K := GaloisField p e) H)
    (hnot_C4_H : ¬ IsAschbacherC4 (K := GaloisField p e) H)
    (hnot_C5_H : ¬ IsAschbacherC5 (K := GaloisField p e) H)
    (hnot_C6_H : ¬ IsAschbacherC6 p (K := GaloisField p e) a0 H)
    (hnot_C7_H : ¬ IsAschbacherC7 (K := GaloisField p e) a0 H)
    (hnot_S_H : ∀ M_S : Subgroup (Perm (Fin a0 → GaloisField p e)), H ≤ M_S → ¬ IsAschbacherClassS p e a0 M_S)
    (B : LinearMap.BilinForm (GaloisField p e) (Fin a0 → GaloisField p e))
    (hBa : B.IsAlt) (hBnd : B.Nondegenerate)
    (hHSp : H ≤ GammaSp (GaloisField p e) (Fin a0 → GaloisField p e) B) : False := by
  let K := GaloisField p e; let V := Fin a0 → K
  have hcardK : Fintype.card K = p ^ e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e (by omega)]
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ p ^ e := calc 2 ≤ p ^ 1 := by simpa using hp2
    _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  have hSp_or_O : Sp K V B ≤ H ∨ (p = 2 ∧ ∃ Q' : QuadraticForm K V,
      QuadraticMap.polarBilin Q' = B ∧ H ≤ GammaOV K V Q') := by
    by_cases hSp : Sp K V B ≤ H
    · exact Or.inl hSp
    · rcases hPrimLit.aschbacher.2.1 p e a0 B H he (by omega) hBa hBnd hHSp hSp with
        h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | ⟨M_S, hHM, _, hS⟩
      · exact absurd h1 hnot_C1_H
      · exact absurd (isAschbacherC2_of_C2Form h2) hnot_C2_H
      · obtain ⟨K', _, _, _, _, _, r, hr, hfin, hHK', _⟩ := h3
        exact absurd (hH_K'_implies_G' K' hHK') (fun h => not_C3_of_AGammaL_cstar he ha0 hcstar K' hr hfin h)
      · exact absurd h4 hnot_C4_H
      · exact absurd h5 hnot_C5_H
      · exact absurd h6 hnot_C6_H
      · exact absurd h7 hnot_C7_H
      · exact Or.inr h8
      · exact absurd hS (hnot_S_H M_S hHM)
  rcases hSp_or_O with hSp | ⟨_, Q, hQB, hHO⟩
  · have hSp_norm : ((Sp K V B).subgroupOf H).Normal := by
      refine ⟨fun ⟨x, _⟩ hx ⟨g, hg⟩ => ?_⟩
      have := (normal_GammaSp_Sp B).conj_mem ⟨x, Sp_le_GammaSp B hx⟩ hx ⟨g, hHSp hg⟩
      simpa [Subgroup.mem_subgroupOf] using this
    have hSp_ne : Sp K V B ≠ ⊥ := by
      intro hbot
      have hge := card_Sp_ge_pow B hBa hBnd
      have hbot1 : Nat.card (⊥ : Subgroup (Perm V)) = 1 := Nat.card_unique
      change (Fintype.card K) ^ (a0 * (a0 - 2) / 2) ≤ Nat.card (Sp K V B) at hge
      rw [hbot, hbot1, hcardK] at hge
      have hlt : 1 < (p ^ e) ^ (a0 * (a0 - 2) / 2) := Nat.one_lt_pow (by
        have : 14 * 12 / 2 ≤ a0 * (a0 - 2) / 2 := Nat.div_le_div_right (Nat.mul_le_mul ha0 (by omega))
        omega) (by omega)
      omega
    have hNidx := hN_index (Sp K V B) hSp hSp_norm hSp_ne
    have hSp_ge : (p ^ e) ^ (a0 * (a0 - 2) / 2) ≤ 4 * Nat.card (Sp K V B) := by
      have h1 := card_Sp_ge_pow B hBa hBnd
      change (Fintype.card K) ^ (a0 * (a0 - 2) / 2) ≤ Nat.card (Sp K V B) at h1
      rw [hcardK] at h1; omega
    let _ : Finite (K ≃+* K) := Finite.of_injective _ DFunLike.coe_injective
    have hcard_idx : Nat.card ((K ≃+* K) × Kˣ) = e * (p ^ e - 1) := by
      rw [Nat.card_prod, card_ringAut_galoisField p (by omega : e ≠ 0), card_units_galoisField_eq p e he]
    let eIdx : ((K ≃+* K) × Kˣ) ≃ Fin (e * (p ^ e - 1)) := Finite.equivFinOfCardEq hcard_idx
    let φ_idx : H → Fin (e * (p ^ e - 1)) := fun g =>
      let hg := hHSp g.2
      eIdx (Classical.choose hg,
        Units.mk0 (Classical.choose (Classical.choose_spec hg))
          (Classical.choose_spec (Classical.choose_spec hg)).1)
    have hφ_fib : ∀ g₁ g₂ : H, φ_idx g₁ = φ_idx g₂ → (g₁⁻¹ * g₂).1 ∈ Sp K V B := by
      intro g₁ g₂ h
      have heq := eIdx.injective h
      have h1 := Classical.choose_spec (Classical.choose_spec (hHSp g₁.2))
      have h2 := Classical.choose_spec (Classical.choose_spec (hHSp g₂.2))
      have hσ : Classical.choose (hHSp g₁.2) = Classical.choose (hHSp g₂.2) := congrArg Prod.fst heq
      have hc : Classical.choose (Classical.choose_spec (hHSp g₁.2)) =
          Classical.choose (Classical.choose_spec (hHSp g₂.2)) := congrArg Units.val (congrArg Prod.snd heq)
      obtain ⟨hc1, ha1, hs1, hb1⟩ := h1; obtain ⟨hc2, ha2, hs2, hb2⟩ := h2
      have hg1_inv_add : ∀ x y, (g₁.1)⁻¹ (x + y) = (g₁.1)⁻¹ x + (g₁.1)⁻¹ y := fun x y =>
        g₁.1.injective (by rw [ha1, perm_apply_inv_self, perm_apply_inv_self, perm_apply_inv_self])
      have hg1_inv_smul : ∀ (a : K) x, (g₁.1)⁻¹ (a • x) = (Classical.choose (hHSp g₁.2)).symm a • (g₁.1)⁻¹ x :=
        fun a x => g₁.1.injective (by rw [hs1, perm_apply_inv_self, perm_apply_inv_self, RingEquiv.apply_symm_apply])
      have hg1_inv_B : ∀ x y, B ((g₁.1)⁻¹ x) ((g₁.1)⁻¹ y) =
          (Classical.choose (hHSp g₁.2)).symm (Classical.choose (Classical.choose_spec (hHSp g₁.2)))⁻¹ *
            (Classical.choose (hHSp g₁.2)).symm (B x y) := fun x y => by
        have hb' := hb1 ((g₁.1)⁻¹ x) ((g₁.1)⁻¹ y); simp only [perm_apply_inv_self] at hb'
        rw [hb', map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1,
          map_one, one_mul]
      let eL : V ≃ₗ[K] V :=
        { toEquiv := (g₁⁻¹ * g₂).1
          map_add' := fun x y => by
            change (g₁.1)⁻¹ (g₂.1 (x + y)) = (g₁.1)⁻¹ (g₂.1 x) + (g₁.1)⁻¹ (g₂.1 y); rw [ha2, hg1_inv_add]
          map_smul' := fun a x => by
            change (g₁.1)⁻¹ (g₂.1 (a • x)) = a • (g₁.1)⁻¹ (g₂.1 x)
            rw [hs2, hg1_inv_smul, ← hσ, RingEquiv.symm_apply_apply] }
      refine ⟨eL, fun x y => ?_, rfl⟩
      change B ((g₁.1)⁻¹ (g₂.1 x)) ((g₁.1)⁻¹ (g₂.1 y)) = B x y
      rw [hg1_inv_B, hb2, map_mul, ← hc, ← hσ, RingEquiv.symm_apply_apply,
        ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1, map_one, one_mul]
    obtain ⟨hC5_ok, hS_ok, hC2a_ok, hC2b_ok, hC1_ok⟩ := vtrans_sp_bounds hp2 he ha0
    obtain ⟨hN0_orb, hnoC2, hnoC4, hnoC5, hnoC6, hnoC7, hnoS⟩ :=
      vtrans_kill_N0_common hPrimLit he ha0 hH_GL hG0_le_H hcardG0_gt horb (e * (p ^ e - 1)) φ_idx hSp hφ_fib
        hNidx hSp_ge hC5_ok hS_ok hC2a_ok hC2b_ok hC1_ok
    let N₀ := Sp K V B ⊓ G₀
    have hN0_not_Sp : ¬ Sp K V B ≤ N₀ := by
      intro hle
      have hcard_le : Nat.card (Sp K V B) ≤ Nat.card N₀ :=
        Nat.card_le_card_of_injective (fun g : Sp K V B => (⟨g.1, hle g.2⟩ : N₀))
          fun _ _ h => Subtype.ext (Subtype.mk.inj h)
      have hpos : 0 < Nat.card N₀ := Nat.card_pos
      have hqgt : 1 < (p ^ e) ^ a0 := Nat.one_lt_pow (by omega) (by omega)
      nlinarith
    rcases hPrimLit.aschbacher.2.1 p e a0 B N₀ he (by omega) hBa hBnd (inf_le_left.trans (Sp_le_GammaSp B)) hN0_not_Sp with
      h1 | h2 | h3 | h4 | h5 | h6 | h7 | ⟨hp_eq2, Q', hQ'B, hN0Q'⟩ | ⟨M_S, hNM, _, hS⟩
    · exact not_C1_of_GammaSp_orbit he B hBa hBnd (inf_le_left.trans (Sp_le_GammaSp B)) hN0_orb hC1_ok h1
    · exact hnoC2 (isAschbacherC2_of_C2Form h2)
    · obtain ⟨K', _, _, _, _, _, r, hr, hfin, _, hSpOrU⟩ := h3
      rcases hSpOrU with ⟨B', hB'a, hB'n, -, hN0Gam⟩ | ⟨-, σ', B', _, -, -, hB', -, -, -, hN0Gam⟩
      · exact vtrans_kill_C3_N0 he ha0 hNidx hSp_ge K' hr hfin (Or.inr (Or.inr ⟨B', hB'a, hB'n, hN0Gam⟩))
      · exact vtrans_kill_C3_N0 he ha0 hNidx hSp_ge K' hr hfin (Or.inr (Or.inl ⟨σ', B', hB', hN0Gam⟩))
    · exact hnoC4 h4
    · exact hnoC5 h5
    · exact hnoC6 h6
    · exact hnoC7 h7
    · have hN0_GOV : N₀ ≤ GOV K V Q' := by
        intro g ⟨hgSp, hgG0⟩
        obtain ⟨L, hBL, rfl⟩ := hgSp
        obtain ⟨_, τ, c, hc, hsmul, hq⟩ := hN0Q' ⟨⟨L, hBL, rfl⟩, hgG0⟩
        have hτ1 : τ = RingEquiv.refl K := by
          have hnt : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
          exact sigma_unique hsmul fun a x => L.map_smul a x
        subst hτ1
        have hqL : ∀ x : V, Q' (L x) = c * Q' x := fun x => by
          have h := hq x; rw [RingEquiv.refl_apply] at h; exact h
        have hc1 : c = 1 := by
          let e₀ : V := Pi.single ⟨0, by omega⟩ 1
          have he₀ : e₀ ≠ 0 := fun h0 => (one_ne_zero (α := K)) (by
            have h00 := congrFun h0 ⟨0, by omega⟩
            rw [Pi.zero_apply] at h00
            simp only [e₀, Pi.single_eq_same] at h00
            exact h00)
          obtain ⟨w, hw⟩ : ∃ w, B e₀ w ≠ 0 := by
            by_contra hall; push Not at hall; exact he₀ (hBnd.1 e₀ hall)
          have hpol : B (L e₀) (L w) = c * B e₀ w := by
            rw [← hQ'B]; simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← map_add, hqL]; ring
          rw [hBL] at hpol
          exact mul_right_cancel₀ hw (by linear_combination hpol.symm)
        exact ⟨L, rfl, fun x => by rw [hqL, hc1, one_mul]⟩
      obtain ⟨m, hm_eq⟩ := hEv
      exact vtrans_char2_sp_gov_contra_eq hp_eq2 (by omega : a0 = 2 * m) he (by omega)
        B hBnd Q' hQ'B N₀ inf_le_left hN0_GOV hNidx
    · exact hnoS M_S hNM hS
  · exact vtrans_kill_H_GammaOV hPrimLit he ha0 he1_ha15 hH_GL hG0_le_H hcardG0_gt horb hcstar
      hH_K'_implies_G' hN_index hnot_C1_H hnot_C2_H hnot_C4_H hnot_C5_H hnot_C6_H hnot_C7_H hnot_S_H
      Q (hQB.symm ▸ hBnd) hHO

theorem vtrans_kill_H_GammaUV_eq (hPrimLit : PrimitiveLiterature)
    {p e f a0 : ℕ} [Fact p.Prime] [Fintype (GaloisField p e)] (he : 1 ≤ e) (he2f : e = 2 * f) (ha0 : 14 ≤ a0)
    {G' G₀ H : Subgroup (Perm (Fin a0 → GaloisField p e))}
    (hH_GL : H ≤ GammaL (GaloisField p e) (Fin a0 → GaloisField p e))
    (hG0_le_H : G₀ ≤ H)
    (hcardG0_gt : (p ^ e) ^ (7 * a0) < Nat.card G₀)
    (horb : ∀ v : Fin a0 → GaloisField p e, v ≠ 0 →
      (p ^ e) ^ a0 ≤ 4 * (p ^ e) ^ 2 * Nat.card (MulAction.orbit G₀ v))
    (hcstar : ∀ x y z : Fin a0 → GaloisField p e, x ≠ y → x ≠ z → y ≠ z →
      ({x, y, z} : Finset (Fin a0 → GaloisField p e)) ∈ Geometry.Cstar G' →
      AffOnLine (K := GaloisField p e) x y z)
    (hH_K'_implies_G' : ∀ (K' : Type) [Field K'] [Finite K'] [Algebra (GaloisField p e) K']
      [Module K' (Fin a0 → GaloisField p e)] [IsScalarTower (GaloisField p e) K' (Fin a0 → GaloisField p e)],
      H ≤ GammaL K' (Fin a0 → GaloisField p e) → G' ≤ AGammaL K' (Fin a0 → GaloisField p e))
    (hN_index : ∀ N : Subgroup (Perm (Fin a0 → GaloisField p e)), N ≤ H → (N.subgroupOf H).Normal → N ≠ ⊥ →
      Nat.card N = (p ^ e) ^ a0 * Nat.card (N ⊓ G₀ : Subgroup (Perm (Fin a0 → GaloisField p e))))
    (hnot_C1_H : ¬ IsAschbacherC1 (K := GaloisField p e) H)
    (hnot_C2_H : ¬ IsAschbacherC2 (K := GaloisField p e) H)
    (hnot_C4_H : ¬ IsAschbacherC4 (K := GaloisField p e) H)
    (hnot_C5_H : ¬ IsAschbacherC5 (K := GaloisField p e) H)
    (hnot_C6_H : ¬ IsAschbacherC6 p (K := GaloisField p e) a0 H)
    (hnot_C7_H : ¬ IsAschbacherC7 (K := GaloisField p e) a0 H)
    (hnot_S_H : ∀ M_S : Subgroup (Perm (Fin a0 → GaloisField p e)), H ≤ M_S → ¬ IsAschbacherClassS p e a0 M_S)
    (σ' : GaloisField p e ≃+* GaloisField p e)
    (B : (Fin a0 → GaloisField p e) → (Fin a0 → GaloisField p e) → GaloisField p e)
    (hσ' : σ'.symm = σ') (hne' : σ' ≠ RingEquiv.refl _) (hB' : IsHermitianForm σ' B)
    (hHU : H ≤ GammaUV (GaloisField p e) (Fin a0 → GaloisField p e) B) : False := by
  subst he2f
  let K := GaloisField p (2 * f); let V := Fin a0 → K
  have hcardK : Fintype.card K = p ^ (2 * f) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (2 * f) (by omega)]
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hf1 : 1 ≤ f := by omega
  have hq4 : 4 ≤ p ^ (2 * f) := calc 4 = 2 ^ 2 := by norm_num
    _ ≤ p ^ 2 := Nat.pow_le_pow_left hp2 2
    _ ≤ p ^ (2 * f) := Nat.pow_le_pow_right (by omega) (by omega)
  have hSU : SUV K V B ≤ H := by
    by_contra hnot
    rcases hPrimLit.aschbacher.2.2.1 p f a0 σ' B H hf1 (by omega) hσ' hne' hB' hHU hnot with
      h1 | h2 | h3 | h4 | h5 | h6 | h7 | ⟨M_S, hHM, _, hS⟩
    · exact hnot_C1_H h1
    · exact hnot_C2_H (isAschbacherC2_of_C2Form h2)
    · obtain ⟨K', _, _, _, _, _, r, hr, -, hfin, _, _, -, -, -, -, -, hGam'⟩ := h3
      exact not_C3_of_AGammaL_cstar he ha0 hcstar K' hr hfin
        (hH_K'_implies_G' K' (hGam'.trans fun _ h => h.1))
    · exact hnot_C4_H (isAschbacherC4_of_C4U h4)
    · exact hnot_C5_H (isAschbacherC5_of_C5U h5)
    · exact hnot_C6_H h6
    · exact hnot_C7_H h7
    · exact hnot_S_H M_S hHM hS
  have hSU_norm : ((SUV K V B).subgroupOf H).Normal := by
    refine ⟨fun ⟨x, _⟩ hx ⟨g, hg⟩ => ?_⟩
    have := (normal_GammaUV_SUV (by omega) B).conj_mem ⟨x, GUV_le_GammaUV B hx.1⟩ hx ⟨g, hHU hg⟩
    simpa [Subgroup.mem_subgroupOf] using this
  have hSU_ge : (p ^ (2 * f)) ^ (a0 * (a0 - 2) / 2) ≤ 4 * Nat.card (SUV K V B) := by
    have h1 := card_SUV_ge_pow hPrimLit.wittGeneral hσ' hne' (by omega) hB'
    change (Fintype.card K) ^ (a0 * (a0 - 2) / 2) ≤ Nat.card (SUV K V B) at h1
    rw [hcardK] at h1; omega
  have hSU_ne : SUV K V B ≠ ⊥ := by
    intro hbot
    have hbot1 : Nat.card (⊥ : Subgroup (Perm V)) = 1 := Nat.card_unique
    rw [hbot, hbot1] at hSU_ge
    have : 4 < (p ^ (2 * f)) ^ (a0 * (a0 - 2) / 2) := by
      calc 4 = 4 ^ 1 := by norm_num
        _ < 4 ^ (a0 * (a0 - 2) / 2) := Nat.pow_lt_pow_right (by norm_num) (by
            have : 14 * 12 / 2 ≤ a0 * (a0 - 2) / 2 := Nat.div_le_div_right (Nat.mul_le_mul ha0 (by omega)); omega)
        _ ≤ (p ^ (2 * f)) ^ (a0 * (a0 - 2) / 2) := Nat.pow_le_pow_left hq4 _
    omega
  have hNidx := hN_index (SUV K V B) hSU hSU_norm hSU_ne
  let Qgrp := GammaUV K V B ⧸ (SUV K V B).subgroupOf (GammaUV K V B)
  let _ : Finite Qgrp := inferInstance
  have hQgrp_le : Nat.card Qgrp ≤ (2 * f) * (p ^ (2 * f) - 1) ^ 2 := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup ((SUV K V B).subgroupOf (GammaUV K V B))
    have hmap : Nat.card ((SUV K V B).subgroupOf (GammaUV K V B)) = Nat.card (SUV K V B) :=
      Nat.card_congr (Equiv.ofBijective
        (fun x : (SUV K V B).subgroupOf (GammaUV K V B) => (⟨x.1.1, x.2⟩ : SUV K V B))
        ⟨fun _ _ h => Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
         fun ⟨x, hx⟩ => ⟨⟨⟨x, GUV_le_GammaUV B hx.1⟩, hx⟩, rfl⟩⟩)
    rw [hmap] at hlag
    have h1 := card_GammaUV_le_mul_SUV (p := p) (f := 2 * f) (by omega) B
    rw [hlag] at h1
    exact Nat.le_of_mul_le_mul_right h1 (Nat.card_pos (α := SUV K V B))
  let eQ : Qgrp ≃ Fin (Nat.card Qgrp) := Finite.equivFinOfCardEq rfl
  let φ_idx : H → Fin (Nat.card Qgrp) := fun g => eQ (QuotientGroup.mk ⟨g.1, hHU g.2⟩)
  have hφ_fib : ∀ g₁ g₂ : H, φ_idx g₁ = φ_idx g₂ → (g₁⁻¹ * g₂).1 ∈ SUV K V B := fun g₁ g₂ h => by
    have hq : QuotientGroup.mk (s := (SUV K V B).subgroupOf (GammaUV K V B)) ⟨g₁.1, hHU g₁.2⟩ =
        QuotientGroup.mk ⟨g₂.1, hHU g₂.2⟩ := eQ.injective h
    have hmem := QuotientGroup.eq.1 hq
    exact hmem
  obtain ⟨hC5_ok, hC2a_ok, hC2b_ok, hC1_ok⟩ := vtrans_unitary_bounds hp2 hf1 ha0 hQgrp_le
  obtain ⟨hN0_orb, hnoC2, hnoC4, hnoC5, hnoC6, hnoC7, hnoS⟩ :=
    vtrans_kill_N0_common hPrimLit he ha0 hH_GL hG0_le_H hcardG0_gt horb (Nat.card Qgrp) φ_idx hSU hφ_fib
      hNidx hSU_ge hC5_ok (fun h => by omega) hC2a_ok hC2b_ok hC1_ok
  let N₀ := SUV K V B ⊓ G₀
  have hN0_not_SU : ¬ SUV K V B ≤ N₀ := by
    intro hle
    have hcard_le : Nat.card (SUV K V B) ≤ Nat.card N₀ :=
      Nat.card_le_card_of_injective (fun g : SUV K V B => (⟨g.1, hle g.2⟩ : N₀))
        fun _ _ h => Subtype.ext (Subtype.mk.inj h)
    have hpos : 0 < Nat.card N₀ := Nat.card_pos
    have hqgt : 1 < (p ^ (2 * f)) ^ a0 := Nat.one_lt_pow (by omega) (by omega)
    nlinarith
  rcases hPrimLit.aschbacher.2.2.1 p f a0 σ' B N₀ hf1 (by omega) hσ' hne' hB'
      (inf_le_left.trans (inf_le_left.trans (GUV_le_GammaUV B))) hN0_not_SU with
    h1 | h2 | h3 | h4 | h5 | h6 | h7 | ⟨M_S, hNM, _, hS⟩
  · exact not_C1_of_GammaUV_orbit he hB' (inf_le_left.trans (inf_le_left.trans (GUV_le_GammaUV B))) hN0_orb hC1_ok h1
  · exact hnoC2 (isAschbacherC2_of_C2Form h2)
  · obtain ⟨K', _, _, _, _, _, r, hr, -, hfin, σ'', B'', -, -, -, hB'', -, hGam⟩ := h3
    exact vtrans_kill_C3_N0 he ha0 hNidx hSU_ge K' hr hfin (Or.inr (Or.inl ⟨σ'', B'', hB'', hGam⟩))
  · exact hnoC4 (isAschbacherC4_of_C4U h4)
  · exact hnoC5 (isAschbacherC5_of_C5U h5)
  · exact hnoC6 h6
  · exact hnoC7 h7
  · exact hnoS M_S hNM hS

end

end GaloisGroups.E2E.Primitive.PhaseC_HA
