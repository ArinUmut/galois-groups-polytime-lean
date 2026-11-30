import Mathlib
import GaloisGroups.E2E.Interface.Literature

/-!
# Orders of primitive groups without large alternating sections (Proposition 1.3, E.13)

Under Maróti's theorem [Mar02, Thm 1.1] (`MarotiTheorem`), a primitive group `G` of degree `n` that is
not a giant, or has `n ≤ C`, satisfies `|G| ≤ 2^{C n}` for `C ≥ 5` (`card_le_of_primitive`). The paper
shows the sharper `log |G| = O(√n log n)`; the proof of Proposition 1.3 only uses `log |G| ≤ B n`
(through `Σ_i a_1 ⋯ a_{i-1} · B a_i ≤ 2 B k`), which this bound gives with `B = C`. The cases:

* `n ≤ C`, and `n ∈ {11, 12, 23, 24}` (this includes the Mathieu groups, plan R-5): `|G| ≤ n! ≤ n^n`;
* Cameron groups of type `(m, k, r)`: `|G| ≤ r! (m!)^r ≤ 2^{3 n}`, `n = C(m,k)^r`
  (`card_productGroup_le`, `cameron_arith`);
* the last case of Maróti's theorem: `|G| ≤ n^{⌊log₂ n⌋ + 1} ≤ 2^{4 n}`.
-/

namespace GaloisGroups.E2E.TowersField

open Equiv MulAction GaloisGroups.E2E

/-! ### Arithmetic -/

theorem self_le_two_pow (a : ℕ) : a ≤ 2 ^ a := (Nat.lt_two_pow_self).le

theorem pow_self_le (a : ℕ) : a ^ a ≤ 2 ^ (a * a) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (self_le_two_pow a) a

theorem factorial_le_two_pow (a : ℕ) : a.factorial ≤ 2 ^ (a * a) :=
  (Nat.factorial_le_pow a).trans (pow_self_le a)

theorem sq_succ_le (L : ℕ) : (L + 1) ^ 2 ≤ 4 * 2 ^ L := by
  induction L with
  | zero => norm_num
  | succ L ih =>
    rcases Nat.lt_or_ge L 2 with h | h
    · interval_cases L <;> norm_num
    · have h2 : (L + 1 + 1) ^ 2 ≤ 2 * (L + 1) ^ 2 := by nlinarith
      calc (L + 1 + 1) ^ 2 ≤ 2 * (L + 1) ^ 2 := h2
        _ ≤ 2 * (4 * 2 ^ L) := by omega
        _ = 4 * 2 ^ (L + 1) := by ring

theorem cameron_arith {m r : ℕ} (hm : 3 ≤ m) (hr : 2 ≤ r) : r ^ 2 + r * m ^ 2 ≤ 3 * m ^ r := by
  induction r, hr using Nat.le_induction with
  | base => nlinarith
  | succ r hr ih =>
    rw [pow_succ]
    have h1 : (r + 1) ^ 2 ≤ 3 * r ^ 2 := by nlinarith
    have h2 : (r + 1) * m ^ 2 ≤ 3 * (r * m ^ 2) := by nlinarith
    have h3 : 3 * (r ^ 2 + r * m ^ 2) ≤ m * (r ^ 2 + r * m ^ 2) := Nat.mul_le_mul_right _ hm
    have h4 : m * (r ^ 2 + r * m ^ 2) ≤ m * (3 * m ^ r) := Nat.mul_le_mul_left _ ih
    calc (r + 1) ^ 2 + (r + 1) * m ^ 2 ≤ 3 * r ^ 2 + 3 * (r * m ^ 2) := Nat.add_le_add h1 h2
      _ = 3 * (r ^ 2 + r * m ^ 2) := by ring
      _ ≤ m * (r ^ 2 + r * m ^ 2) := h3
      _ ≤ m * (3 * m ^ r) := h4
      _ = 3 * (m ^ r * m) := by ring

theorem choose_mono_half {m a : ℕ} : ∀ b, a ≤ b → 2 * b < m → m.choose a ≤ m.choose b := by
  intro b
  induction b with
  | zero => intro h _; rw [Nat.le_zero.1 h]
  | succ b ih =>
    intro hab hb
    rcases Nat.eq_or_lt_of_le hab with h | h
    · rw [h]
    · exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-! ### Cameron groups -/

theorem card_productGroup_le {Δ : Type*} [Fintype Δ] [DecidableEq Δ] (H : Subgroup (Perm Δ))
    (r : ℕ) : Nat.card (productGroup H r) ≤ r.factorial * Nat.card H ^ r := by
  classical
  have hex : ∀ g : productGroup H r, ∃ p : Perm (Fin r) × (Fin r → H),
      ∀ z l, g.1 z (p.1 l) = (p.2 l : Perm Δ) (z l) := by
    rintro ⟨g, τ, σ, hσ, h⟩
    exact ⟨(τ, fun l => ⟨σ l, hσ l⟩), h⟩
  choose Φ hΦ using hex
  have hinj : Function.Injective Φ := by
    intro g g' he
    apply Subtype.ext
    ext z m
    have e1 := hΦ g z ((Φ g).1.symm m)
    have e2 := hΦ g' z ((Φ g').1.symm m)
    rw [Equiv.apply_symm_apply] at e1 e2
    rw [e1, e2, he]
  calc Nat.card (productGroup H r) ≤ Nat.card (Perm (Fin r) × (Fin r → H)) :=
        Nat.card_le_card_of_injective Φ hinj
    _ = r.factorial * Nat.card H ^ r := by
        rw [Nat.card_prod, Nat.card_fun, Nat.card_perm]
        simp

theorem card_cameron_le {Ω : Type*} [Fintype Ω] (G : Subgroup (Perm Ω)) {m k r : ℕ}
    (h : IsCameron G m k r) : Nat.card G ≤ 2 ^ (3 * Fintype.card Ω) := by
  classical
  obtain ⟨hk, hkm, hr, hkr, e, -, htop⟩ := h
  have hcardΩ : Fintype.card Ω = m.choose k ^ r := by
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_finset_len,
      Fintype.card_fin]
  have hG : Nat.card G ≤ Nat.card (cameronTop m k r) := by
    have h1 : Nat.card G = Nat.card (G.map (Equiv.permCongrHom e).toMonoidHom) :=
      (Nat.card_congr (G.equivMapOfInjective _ (Equiv.permCongrHom e).injective).toEquiv)
    rw [h1]
    exact Subgroup.card_le_of_le (G := Perm (Fin r → KSet m k)) htop
  have hH : Nat.card (ksetHom (Fin m) k).range ≤ m.factorial := by
    have h1 : Nat.card (ksetHom (Fin m) k).range ≤ Nat.card (Perm (Fin m)) :=
      Nat.card_le_card_of_surjective _ (MonoidHom.rangeRestrict_surjective _)
    rw [Nat.card_perm, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin] at h1
    exact h1
  have hT := card_productGroup_le (ksetHom (Fin m) k).range r
  have hm3 : 3 ≤ m := by omega
  have hmk : m ≤ m.choose k := by
    have := choose_mono_half (m := m) (a := 1) k hk hkm
    rwa [Nat.choose_one_right] at this
  -- `r! (m!)^r ≤ 2^{r·r} 2^{r·m·m}`
  have hbound : Nat.card (cameronTop m k r) ≤ 2 ^ (r * r + r * (m * m)) := by
    refine hT.trans ?_
    rw [pow_add]
    apply Nat.mul_le_mul (factorial_le_two_pow r)
    calc Nat.card (ksetHom (Fin m) k).range ^ r ≤ m.factorial ^ r := Nat.pow_le_pow_left hH r
      _ ≤ (2 ^ (m * m)) ^ r := Nat.pow_le_pow_left (factorial_le_two_pow m) r
      _ = 2 ^ (r * (m * m)) := by rw [← pow_mul, mul_comm]
  refine hG.trans (hbound.trans (Nat.pow_le_pow_right (by norm_num) ?_))
  rw [hcardΩ]
  rcases Nat.lt_or_ge r 2 with hr2 | hr2
  · -- `r = 1`, `k ≥ 2`
    have hr1 : r = 1 := by omega
    subst hr1
    have hk2 : 2 ≤ k := by
      by_contra hk2
      exact hkr (by simp only [Prod.mk.injEq, and_true]; omega)
    have hc2 : m.choose 2 ≤ m.choose k := choose_mono_half (a := 2) k hk2 hkm
    have h2 : 2 * m.choose 2 = m * (m - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    have hm5 : 5 ≤ m := by omega
    simp only [pow_one]
    have : m * (m - 1) * 3 ≥ 2 * (1 + m * m) := by
      cases m with
      | zero => omega
      | succ m => simp only [Nat.add_sub_cancel]; nlinarith
    nlinarith
  · have hpow : m ^ r ≤ m.choose k ^ r := Nat.pow_le_pow_left hmk r
    have := cameron_arith hm3 hr2
    nlinarith

/-! ### The bound -/

/-- **Primitive groups without large alternating sections.** Under `MarotiTheorem`, a primitive
group of degree `n` with `n ≤ C` or not containing `A_n` has order at most `2^{C n}` (`C ≥ 5`). -/
theorem card_le_of_primitive (hM : MarotiTheorem) {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (G : Subgroup (Perm Ω)) (hprim : IsPreprimitive G Ω) {C : ℕ} (hC : 5 ≤ C)
    (hng : Fintype.card Ω ≤ C ∨ ¬ IsGiant G) : Nat.card G ≤ 2 ^ (C * Fintype.card Ω) := by
  set n := Fintype.card Ω with hn
  have hperm : Nat.card G ≤ n.factorial := by
    refine (Subgroup.card_le_card_group G).trans (le_of_eq ?_)
    rw [Nat.card_perm, Nat.card_eq_fintype_card]
  have hfact : ∀ B, n ≤ 2 ^ B → n.factorial ≤ 2 ^ (B * n) := fun B hB => by
    refine (Nat.factorial_le_pow n).trans ?_
    rw [pow_mul]; exact Nat.pow_le_pow_left hB n
  rcases hng with hle | hng
  · refine hperm.trans ((hfact C ((self_le_two_pow n).trans ?_)).trans ?_)
    · exact Nat.pow_le_pow_right (by norm_num) hle
    · exact Nat.pow_le_pow_right (by norm_num) le_rfl
  rcases hM Ω G hprim with hg | hcam | hsmall | hmar
  · exact absurd hg hng
  · obtain ⟨m, k, r, h⟩ := hcam
    exact (card_cameron_le G h).trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  · have h24 : n ≤ 2 ^ 5 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hsmall
      rcases hsmall with h | h | h | h <;> rw [← hn] at h <;> omega
    exact hperm.trans ((hfact 5 h24).trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith)))
  · rw [← hn] at hmar
    set L := Nat.log 2 n
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · have h1 := hperm
      rw [h0, Nat.factorial_zero] at h1
      rw [h0, mul_zero, pow_zero]
      exact h1
    have hprod : ∏ i ∈ Finset.range L, (n - 2 ^ i) ≤ n ^ L := by
      calc ∏ i ∈ Finset.range L, (n - 2 ^ i) ≤ ∏ _i ∈ Finset.range L, n :=
            Finset.prod_le_prod' fun i _ => Nat.sub_le n _
        _ = n ^ L := by rw [Finset.prod_const, Finset.card_range]
    have hnL : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hLn : 2 ^ L ≤ n := Nat.pow_log_le_self 2 hpos.ne'
    calc Nat.card G ≤ n * n ^ L := hmar.trans (Nat.mul_le_mul_left n hprod)
      _ = n ^ (L + 1) := by ring
      _ ≤ (2 ^ (L + 1)) ^ (L + 1) := Nat.pow_le_pow_left hnL.le _
      _ = 2 ^ ((L + 1) ^ 2) := by rw [← pow_mul, sq]
      _ ≤ 2 ^ (C * n) := by
          apply Nat.pow_le_pow_right (by norm_num)
          have := sq_succ_le L
          nlinarith

end GaloisGroups.E2E.TowersField
