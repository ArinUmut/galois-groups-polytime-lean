import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.SubgroupInvFoldBase

/-!
# Subcase 4b Specification and Cost (`SubgroupInvCase4b`)

Proves the correctness and recursive cost bound (`subcase4bInvP_spec_and_cost`) for
`subcase4bInvP` (`Full_B_Algorithm.md` Theorem 3.1, Subcase 4b).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Polynomial Finset BigOperators MulAction SimpleQuotients
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Pure natural-number size, degree, gate, and cost helpers -/

section Subcase4bHelpers

lemma nat_size_lt_of_two_mul_le {a b : ℕ} (ha : 1 ≤ a) (hle : 2 * a ≤ b) :
    a.size < b.size := by
  have hs0 : a.size ≠ 0 := fun h0 => by
    have hlt := (Nat.size_le (m := a) (n := 0)).1 h0.le
    simp at hlt; omega
  have hnot : ¬ a < 2 ^ (a.size - 1) := fun hlt => by
    have hle' := (Nat.size_le (m := a) (n := a.size - 1)).2 hlt
    omega
  have hlow : 2 ^ (a.size - 1) ≤ a := Nat.le_of_not_lt hnot
  have hpow : 2 ^ a.size ≤ b := by
    calc 2 ^ a.size = 2 * 2 ^ (a.size - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hs0), pow_succ']
      _ ≤ 2 * a := Nat.mul_le_mul_left 2 hlow
      _ ≤ b := hle
  by_contra hnb
  have hblt : b < 2 ^ a.size := (Nat.size_le (m := b) (n := a.size)).1 (Nat.le_of_not_lt hnb)
  omega

private lemma list_flatMap_length_le {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hf : ∀ x ∈ l, (f x).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have ha := hf a List.mem_cons_self
    have htl := ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
    calc (f a).length + (tl.flatMap f).length
        ≤ k + tl.length * k := Nat.add_le_add ha htl
      _ = (tl.length + 1) * k := by ring

private lemma sub4b_sb0_size_le {r₀ n X₀ cBit : ℕ}
    (hr0 : r₀ ≤ X₀) (hc : cBit ≤ n ^ 3 + 1) (hn : n ≤ X₀) (hX1 : 1 ≤ X₀) :
    2 + 3 * r₀ + cBit + 2 ≤ 16 * X₀ ^ 3 := by
  have hn3 : n ^ 3 ≤ X₀ ^ 3 := Nat.pow_le_pow_left hn 3
  have h1 : X₀ ≤ X₀ ^ 3 := le_self_pow₀ hX1 (by decide)
  have h0 : 1 ≤ X₀ ^ 3 := Nat.one_le_pow 3 X₀ hX1
  omega

private lemma sub4b_w1'_meas_le {r₀ X₀ sz₁ deg₁ szS degS bM : ℕ}
    (h16 : 1 ≤ 16 ^ r₀) (hX1 : 1 ≤ X₀)
    (hsz₁ : sz₁ ≤ 16 ^ r₀ * (8400 * X₀ ^ 3))
    (hdeg₁ : deg₁ ≤ 16 ^ r₀ * (400 * X₀ ^ 2))
    (hszS : szS ≤ 16 * X₀ ^ 3)
    (hdegS : degS ≤ 1 + 2 * X₀)
    (hbM : bM ≤ X₀ ^ 3 + 2) :
    sz₁ + szS + bM + 3 ≤ 16 ^ r₀ * (9000 * X₀ ^ 3) ∧
    max deg₁ degS + 2 ≤ 16 ^ r₀ * (500 * X₀ ^ 2) := by
  have h0 : 1 ≤ X₀ ^ 3 := Nat.one_le_pow 3 X₀ hX1
  have hsq : 1 ≤ X₀ ^ 2 := Nat.one_le_pow 2 X₀ hX1
  have hXsq : X₀ ≤ X₀ ^ 2 := le_self_pow₀ hX1 (by decide)
  have hszS' : szS ≤ 16 ^ r₀ * (16 * X₀ ^ 3) := by nlinarith
  have hbM' : bM + 3 ≤ 16 ^ r₀ * (6 * X₀ ^ 3) := by nlinarith
  have hsz : sz₁ + szS + bM + 3 ≤ 16 ^ r₀ * (9000 * X₀ ^ 3) := by
    calc sz₁ + szS + bM + 3
        ≤ 16 ^ r₀ * (8400 * X₀ ^ 3) + 16 ^ r₀ * (16 * X₀ ^ 3) + 16 ^ r₀ * (6 * X₀ ^ 3) := by omega
      _ = 16 ^ r₀ * (8422 * X₀ ^ 3) := by ring
      _ ≤ 16 ^ r₀ * (9000 * X₀ ^ 3) := by gcongr; omega
  have hdegS' : degS + 2 ≤ 16 ^ r₀ * (5 * X₀ ^ 2) := by nlinarith
  have hdeg : max deg₁ degS + 2 ≤ 16 ^ r₀ * (500 * X₀ ^ 2) := by
    rcases le_total deg₁ degS with h | h
    · rw [Nat.max_eq_right h]
      exact hdegS'.trans (Nat.mul_le_mul_left _ (by gcongr; omega))
    · rw [Nat.max_eq_left h]
      calc deg₁ + 2 ≤ 16 ^ r₀ * (400 * X₀ ^ 2) + 2 := by omega
        _ ≤ 16 ^ r₀ * (400 * X₀ ^ 2) + 16 ^ r₀ * (2 * X₀ ^ 2) := by nlinarith
        _ = 16 ^ r₀ * (402 * X₀ ^ 2) := by ring
        _ ≤ 16 ^ r₀ * (500 * X₀ ^ 2) := by gcongr; omega
  exact ⟨hsz, hdeg⟩

private lemma sub4b_zW'_gates_deg_le {d r₀ r n q₁ g₁ d₁ szS degS : ℕ}
    (hd : 2 ≤ d) (hr0 : 2 ≤ r₀) (hprod : r₀ * d = r) (hr0_n : r₀ ≤ n) (hq1 : 1 ≤ q₁)
    (hg₁ : g₁ + 3 ≤ 400 * q₁ * 16 ^ r₀ * (n + 2))
    (hd₁ : d₁ ≤ 400 * q₁ * 16 ^ r₀ * (n + 2))
    (hszS : szS = 2 + 3 * r₀) (hdegS : degS ≤ 1 + 2 * r₀) :
    d * ((g₁ + szS + 3) + 2) + 2 + 3 ≤ 20 * q₁ * 16 ^ r * (n + 2) ∧
    max 1 (max (max d₁ degS + 2) 1 + 1) + d * (max (max d₁ degS + 2) 1 + 1) ≤
      20 * q₁ * 16 ^ r * (n + 2) := by
  have h16 : 1 ≤ 16 ^ r₀ := Nat.one_le_pow r₀ 16 (by decide)
  have hq16 : 1 ≤ q₁ * 16 ^ r₀ := Nat.mul_pos hq1 h16
  have hn2 : 2 ≤ n + 2 := by omega
  have h1 : (g₁ + szS + 3) + 2 ≤ 405 * q₁ * 16 ^ r₀ * (n + 2) := by
    have h4n : 3 * r₀ + 4 ≤ 4 * (n + 2) := by omega
    have h4q : 4 * (n + 2) ≤ 5 * q₁ * 16 ^ r₀ * (n + 2) := by nlinarith
    calc (g₁ + szS + 3) + 2 = (g₁ + 3) + (3 * r₀ + 4) := by rw [hszS]; omega
      _ ≤ 400 * q₁ * 16 ^ r₀ * (n + 2) + 5 * q₁ * 16 ^ r₀ * (n + 2) := Nat.add_le_add hg₁ (h4n.trans h4q)
      _ = 405 * q₁ * 16 ^ r₀ * (n + 2) := by ring
  have h2 : max (max d₁ degS + 2) 1 + 1 ≤ 405 * q₁ * 16 ^ r₀ * (n + 2) := by
    have hS : degS ≤ 2 * (n + 2) := by omega
    have hM : max d₁ degS ≤ 400 * q₁ * 16 ^ r₀ * (n + 2) := max_le hd₁ (by nlinarith)
    have h3q : 3 ≤ 5 * q₁ * 16 ^ r₀ * (n + 2) := by nlinarith
    have hA : max d₁ degS + 3 ≤ 405 * q₁ * 16 ^ r₀ * (n + 2) := by
      calc max d₁ degS + 3 ≤ 400 * q₁ * 16 ^ r₀ * (n + 2) + 5 * q₁ * 16 ^ r₀ * (n + 2) :=
            Nat.add_le_add hM h3q
        _ = 405 * q₁ * 16 ^ r₀ * (n + 2) := by ring
    have h2pos : 2 ≤ max d₁ degS + 2 := by omega
    rw [Nat.max_eq_left (by omega)]
    exact hA
  have harith := arith_subcase4b_deg_gates hd hr0
  have hexp : 16 ^ (d * r₀ - r₀) * 16 ^ r₀ = 16 ^ r := by
    have hle : r₀ ≤ d * r₀ := Nat.le_mul_of_pos_left r₀ (by omega)
    rw [← pow_add, Nat.sub_add_cancel hle, mul_comm d r₀, hprod]
  have hstep : (d + 1) * (405 * q₁ * 16 ^ r₀ * (n + 2)) ≤ 20 * q₁ * 16 ^ r * (n + 2) := by
    calc (d + 1) * (405 * q₁ * 16 ^ r₀ * (n + 2))
        = ((d + 1) * 405) * (q₁ * 16 ^ r₀ * (n + 2)) := by ring
      _ ≤ (20 * 16 ^ (d * r₀ - r₀)) * (q₁ * 16 ^ r₀ * (n + 2)) := Nat.mul_le_mul_right _ harith
      _ = 20 * q₁ * (16 ^ (d * r₀ - r₀) * 16 ^ r₀) * (n + 2) := by ring
      _ = 20 * q₁ * 16 ^ r * (n + 2) := by rw [hexp]
  refine ⟨?_, ?_⟩
  · have hpos5 : 5 ≤ (g₁ + szS + 3) + 2 := by omega
    calc d * ((g₁ + szS + 3) + 2) + 2 + 3
        ≤ d * ((g₁ + szS + 3) + 2) + ((g₁ + szS + 3) + 2) := by omega
      _ = (d + 1) * ((g₁ + szS + 3) + 2) := by ring
      _ ≤ (d + 1) * (405 * q₁ * 16 ^ r₀ * (n + 2)) := Nat.mul_le_mul_left _ h1
      _ ≤ 20 * q₁ * 16 ^ r * (n + 2) := hstep
  · have hmax1 : max 1 (max (max d₁ degS + 2) 1 + 1) = max (max d₁ degS + 2) 1 + 1 :=
      Nat.max_eq_right (by omega)
    rw [hmax1]
    calc (max (max d₁ degS + 2) 1 + 1) + d * (max (max d₁ degS + 2) 1 + 1)
        = (d + 1) * (max (max d₁ degS + 2) 1 + 1) := by ring
      _ ≤ (d + 1) * (405 * q₁ * 16 ^ r₀ * (n + 2)) := Nat.mul_le_mul_left _ h2
      _ ≤ 20 * q₁ * 16 ^ r * (n + 2) := hstep

private lemma sub4b_comb_gates_deg_le {q₁ q₂ q r n gW gS dW dS : ℕ}
    (hq1 : 2 * q₁ ≤ q) (hq2 : 2 * q₂ ≤ q) (hq : 1 ≤ q)
    (hgW : gW + 3 ≤ 20 * q₁ * 16 ^ r * (n + 2))
    (hgS : gS + 3 ≤ 400 * q₂ * 16 ^ r * (n + 2))
    (hdW : dW ≤ 20 * q₁ * 16 ^ r * (n + 2))
    (hdS : dS ≤ 400 * q₂ * 16 ^ r * (n + 2)) :
    (gW + gS + 3) + 3 ≤ 400 * q * 16 ^ r * (n + 2) ∧
    max dW dS + 2 ≤ 400 * q * 16 ^ r * (n + 2) := by
  have h16 : 1 ≤ 16 ^ r := Nat.one_le_pow r 16 (by decide)
  have hq16 : 1 ≤ q * 16 ^ r * (n + 2) := by nlinarith
  have hgW' : gW + 3 ≤ 10 * q * 16 ^ r * (n + 2) := by
    calc gW + 3 ≤ 20 * q₁ * 16 ^ r * (n + 2) := hgW
      _ = 10 * (2 * q₁) * 16 ^ r * (n + 2) := by ring
      _ ≤ 10 * q * 16 ^ r * (n + 2) := by gcongr
  have hgS' : gS + 3 ≤ 200 * q * 16 ^ r * (n + 2) := by
    calc gS + 3 ≤ 400 * q₂ * 16 ^ r * (n + 2) := hgS
      _ = 200 * (2 * q₂) * 16 ^ r * (n + 2) := by ring
      _ ≤ 200 * q * 16 ^ r * (n + 2) := by gcongr
  have hg : (gW + gS + 3) + 3 ≤ 400 * q * 16 ^ r * (n + 2) := by
    calc (gW + gS + 3) + 3 = (gW + 3) + (gS + 3) := by omega
      _ ≤ 10 * q * 16 ^ r * (n + 2) + 200 * q * 16 ^ r * (n + 2) := Nat.add_le_add hgW' hgS'
      _ = 210 * q * 16 ^ r * (n + 2) := by ring
      _ ≤ 400 * q * 16 ^ r * (n + 2) := by gcongr; omega
  have hdW' : dW ≤ 200 * q * 16 ^ r * (n + 2) := by nlinarith
  have hdS' : dS ≤ 200 * q * 16 ^ r * (n + 2) := by nlinarith
  have hd : max dW dS + 2 ≤ 400 * q * 16 ^ r * (n + 2) := by
    have hM : max dW dS ≤ 200 * q * 16 ^ r * (n + 2) := max_le hdW' hdS'
    calc max dW dS + 2 ≤ 200 * q * 16 ^ r * (n + 2) + 200 * q * 16 ^ r * (n + 2) := by nlinarith
      _ = 400 * q * 16 ^ r * (n + 2) := by ring
  exact ⟨hg, hd⟩

private lemma sub4b_bfs_w'_cost_le {r₀ X₀ n M_amb lenG' Kmem Kr M_mem : ℕ}
    (hX1 : 1 ≤ X₀) (hX2 : 2 ≤ X₀) (hn : n ≤ X₀) (hM : M_amb + 2 ≤ X₀)
    (hlenG' : lenG' ≤ n * n)
    (hM_mem : M_mem = Kmem * 2 ^ ((4 * Kmem) * r₀) * X₀ ^ (18 * Kmem)) :
    Kr * (n + lenG' + 2) ^ Kr +
      Kr * (n + max M_amb 1 * (n * n) + 2) ^ Kr +
      (max M_amb 1 * (2 * (n * n) * (max M_amb 1 * M_mem)) +
        max M_amb 1 * (n * n) * (max M_amb 1 * M_mem)) ≤
      (2 * Kr + 3 * Kmem) * 2 ^ ((4 * Kmem) * r₀) * X₀ ^ (4 * Kr + 18 * Kmem + 4) := by
  have h4 : 4 ≤ X₀ ^ 2 := by nlinarith
  have hsq_n : n * n ≤ X₀ ^ 2 := (Nat.mul_le_mul hn hn).trans_eq (sq X₀).symm
  have hX_sq : X₀ ≤ X₀ ^ 2 := le_self_pow₀ hX1 (by decide)
  have hcap : max M_amb 1 ≤ X₀ := by omega
  have harg1 : n + lenG' + 2 ≤ X₀ ^ 4 := by
    have h0 := four_terms_sq_le_pow4 hX2 (hlenG'.trans hsq_n) h4
    omega
  have harg2 : n + max M_amb 1 * (n * n) + 2 ≤ X₀ ^ 4 := by
    have hmul : max M_amb 1 * (n * n) ≤ X₀ ^ 3 := (Nat.mul_le_mul hcap hsq_n).trans_eq (by ring)
    have hX3 : X₀ ≤ X₀ ^ 3 := le_self_pow₀ hX1 (by decide)
    have hsq3 : X₀ ^ 2 ≤ X₀ ^ 3 := Nat.pow_le_pow_right hX1 (by decide)
    have hn2_sq : n + 2 ≤ X₀ ^ 2 := by
      calc n + 2 ≤ X₀ + X₀ := by omega
        _ = 2 * X₀ := by ring
        _ ≤ X₀ * X₀ := Nat.mul_le_mul_right X₀ hX2
        _ = X₀ ^ 2 := (sq X₀).symm
    calc n + max M_amb 1 * (n * n) + 2 = (n + 2) + max M_amb 1 * (n * n) := by ring
      _ ≤ X₀ ^ 3 + X₀ ^ 3 := Nat.add_le_add (hn2_sq.trans hsq3) hmul
      _ = 2 * X₀ ^ 3 := by ring
      _ ≤ X₀ * X₀ ^ 3 := Nat.mul_le_mul_right _ hX2
      _ = X₀ ^ 4 := by ring
  set Ftot := 4 * Kr + 18 * Kmem + 4
  set Ptot := 2 ^ ((4 * Kmem) * r₀) * X₀ ^ Ftot
  have hp1 : 1 ≤ 2 ^ ((4 * Kmem) * r₀) := Nat.one_le_two_pow
  have hF1 : X₀ ^ (4 * Kr) ≤ X₀ ^ Ftot := Nat.pow_le_pow_right hX1 (by dsimp only [Ftot]; omega)
  have ht1 : Kr * (n + lenG' + 2) ^ Kr ≤ Kr * Ptot := by
    have h1 : (n + lenG' + 2) ^ Kr ≤ X₀ ^ (4 * Kr) :=
      (Nat.pow_le_pow_left harg1 Kr).trans (by rw [← pow_mul])
    calc Kr * (n + lenG' + 2) ^ Kr ≤ Kr * X₀ ^ (4 * Kr) := Nat.mul_le_mul_left _ h1
      _ ≤ Kr * X₀ ^ Ftot := Nat.mul_le_mul_left _ hF1
      _ = Kr * (1 * X₀ ^ Ftot) := by ring
      _ ≤ Kr * (2 ^ ((4 * Kmem) * r₀) * X₀ ^ Ftot) := by gcongr
      _ = Kr * Ptot := rfl
  have ht2 : Kr * (n + max M_amb 1 * (n * n) + 2) ^ Kr ≤ Kr * Ptot := by
    have h2 : (n + max M_amb 1 * (n * n) + 2) ^ Kr ≤ X₀ ^ (4 * Kr) :=
      (Nat.pow_le_pow_left harg2 Kr).trans (by rw [← pow_mul])
    calc Kr * (n + max M_amb 1 * (n * n) + 2) ^ Kr ≤ Kr * X₀ ^ (4 * Kr) := Nat.mul_le_mul_left _ h2
      _ ≤ Kr * X₀ ^ Ftot := Nat.mul_le_mul_left _ hF1
      _ = Kr * (1 * X₀ ^ Ftot) := by ring
      _ ≤ Kr * (2 ^ ((4 * Kmem) * r₀) * X₀ ^ Ftot) := by gcongr
      _ = Kr * Ptot := rfl
  have hF2 : X₀ ^ (18 * Kmem + 4) ≤ X₀ ^ Ftot := Nat.pow_le_pow_right hX1 (by dsimp only [Ftot]; omega)
  have ht3a : max M_amb 1 * (2 * (n * n) * (max M_amb 1 * M_mem)) ≤ 2 * Kmem * Ptot := by
    subst hM_mem
    calc max M_amb 1 * (2 * (n * n) * (max M_amb 1 * (Kmem * 2 ^ ((4 * Kmem) * r₀) * X₀ ^ (18 * Kmem))))
        ≤ X₀ * (2 * X₀ ^ 2 * (X₀ * (Kmem * 2 ^ ((4 * Kmem) * r₀) * X₀ ^ (18 * Kmem)))) := by gcongr
      _ = 2 * Kmem * (2 ^ ((4 * Kmem) * r₀) * X₀ ^ (18 * Kmem + 4)) := by ring
      _ ≤ 2 * Kmem * Ptot := by dsimp only [Ptot]; gcongr
  have ht3b : max M_amb 1 * (n * n) * (max M_amb 1 * M_mem) ≤ Kmem * Ptot := by
    subst hM_mem
    calc max M_amb 1 * (n * n) * (max M_amb 1 * (Kmem * 2 ^ ((4 * Kmem) * r₀) * X₀ ^ (18 * Kmem)))
        ≤ X₀ * X₀ ^ 2 * (X₀ * (Kmem * 2 ^ ((4 * Kmem) * r₀) * X₀ ^ (18 * Kmem))) := by gcongr
      _ = Kmem * (2 ^ ((4 * Kmem) * r₀) * X₀ ^ (18 * Kmem + 4)) := by ring
      _ ≤ Kmem * Ptot := by dsimp only [Ptot]; gcongr
  calc Kr * (n + lenG' + 2) ^ Kr + Kr * (n + max M_amb 1 * (n * n) + 2) ^ Kr +
        (max M_amb 1 * (2 * (n * n) * (max M_amb 1 * M_mem)) +
          max M_amb 1 * (n * n) * (max M_amb 1 * M_mem))
      ≤ Kr * Ptot + Kr * Ptot + (2 * Kmem * Ptot + Kmem * Ptot) :=
        Nat.add_le_add (Nat.add_le_add ht1 ht2) (Nat.add_le_add ht3a ht3b)
    _ = (2 * Kr + 3 * Kmem) * Ptot := by ring
    _ = (2 * Kr + 3 * Kmem) * 2 ^ ((4 * Kmem) * r₀) * X₀ ^ Ftot := by ring

private lemma sub4b_rec_combine_cost {C_rec E F r₀ r X₀ q₁ q₂ q cost1 cost2 : ℕ}
    (hE : 1 ≤ E) (hr_sub : r₀ + 2 ≤ r) (hq1 : 2 * q₁ ≤ q) (hq2 : 2 * q₂ ≤ q)
    (hc1 : cost1 ≤ C_rec * q₁ * 2 ^ (E * r₀) * X₀ ^ F)
    (hc2 : cost2 ≤ C_rec * q₂ * 2 ^ (E * r) * X₀ ^ F) :
    8 * (cost1 + cost2) ≤ 5 * (C_rec * q * 2 ^ (E * r) * X₀ ^ F) := by
  have h2_E : 4 ≤ 2 ^ (2 * E) := by
    have : 2 ≤ 2 * E := by omega
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ (2 * E) := Nat.pow_le_pow_right (by decide : 0 < 2) this
  have h4pow : 4 * 2 ^ (E * r₀) ≤ 2 ^ (E * r) := by
    calc 4 * 2 ^ (E * r₀) ≤ 2 ^ (2 * E) * 2 ^ (E * r₀) := Nat.mul_le_mul_right _ h2_E
      _ = 2 ^ (E * (r₀ + 2)) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (E * r) := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left E hr_sub)
  have h8c1 : 8 * cost1 ≤ 1 * (C_rec * q * 2 ^ (E * r) * X₀ ^ F) := by
    calc 8 * cost1 ≤ C_rec * (2 * q₁) * (4 * 2 ^ (E * r₀)) * X₀ ^ F := by
          calc 8 * cost1 ≤ 8 * (C_rec * q₁ * 2 ^ (E * r₀) * X₀ ^ F) := Nat.mul_le_mul_left 8 hc1
            _ = C_rec * (2 * q₁) * (4 * 2 ^ (E * r₀)) * X₀ ^ F := by ring
      _ ≤ C_rec * q * 2 ^ (E * r) * X₀ ^ F := by gcongr
      _ = 1 * (C_rec * q * 2 ^ (E * r) * X₀ ^ F) := (one_mul _).symm
  have h8c2 : 8 * cost2 ≤ 4 * (C_rec * q * 2 ^ (E * r) * X₀ ^ F) := by
    calc 8 * cost2 ≤ 4 * (C_rec * (2 * q₂) * 2 ^ (E * r) * X₀ ^ F) := by
          calc 8 * cost2 ≤ 8 * (C_rec * q₂ * 2 ^ (E * r) * X₀ ^ F) := Nat.mul_le_mul_left 8 hc2
            _ = 4 * (C_rec * (2 * q₂) * 2 ^ (E * r) * X₀ ^ F) := by ring
      _ ≤ 4 * (C_rec * q * 2 ^ (E * r) * X₀ ^ F) := by gcongr
  calc 8 * (cost1 + cost2) = 8 * cost1 + 8 * cost2 := Nat.mul_add 8 cost1 cost2
    _ ≤ 1 * (C_rec * q * 2 ^ (E * r) * X₀ ^ F) + 4 * (C_rec * q * 2 ^ (E * r) * X₀ ^ F) :=
      Nat.add_le_add h8c1 h8c2
    _ = 5 * (C_rec * q * 2 ^ (E * r) * X₀ ^ F) := by ring

private lemma sub4b_rec_true_cost {C_rec E F r₀ r X₀ q₁ q cost1 : ℕ}
    (hE : 1 ≤ E) (hr_sub : r₀ + 2 ≤ r) (hq1 : q₁ ≤ q)
    (hc1 : cost1 ≤ C_rec * q₁ * 2 ^ (E * r₀) * X₀ ^ F) :
    8 * cost1 ≤ 5 * (C_rec * q * 2 ^ (E * r) * X₀ ^ F) := by
  have h2_E : 4 ≤ 2 ^ (2 * E) := by
    have : 2 ≤ 2 * E := by omega
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ (2 * E) := Nat.pow_le_pow_right (by decide : 0 < 2) this
  have h4pow : 4 * 2 ^ (E * r₀) ≤ 2 ^ (E * r) := by
    calc 4 * 2 ^ (E * r₀) ≤ 2 ^ (2 * E) * 2 ^ (E * r₀) := Nat.mul_le_mul_right _ h2_E
      _ = 2 ^ (E * (r₀ + 2)) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (E * r) := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left E hr_sub)
  calc 8 * cost1 ≤ 2 * (C_rec * q₁ * (4 * 2 ^ (E * r₀)) * X₀ ^ F) := by
        calc 8 * cost1 ≤ 8 * (C_rec * q₁ * 2 ^ (E * r₀) * X₀ ^ F) := Nat.mul_le_mul_left 8 hc1
          _ = 2 * (C_rec * q₁ * (4 * 2 ^ (E * r₀)) * X₀ ^ F) := by ring
    _ ≤ 2 * (C_rec * q * 2 ^ (E * r) * X₀ ^ F) := by gcongr
    _ ≤ 5 * (C_rec * q * 2 ^ (E * r) * X₀ ^ F) := by gcongr; decide

private lemma sub4b_local_sum_le {C_4b E_4b F_4b r₀ r X₀
    Kpst Kr KsepB Kbfs Ksp Kmem Ksym Ksub Kca : ℕ}
    (hX1 : 1 ≤ X₀) (hr0_r : r₀ ≤ r)
    (hC : Kpst + Kr + KsepB + Kbfs + Ksp + (2 * Kr + 3 * Kmem) + Ksym + Ksub + Kbfs + Kca ≤ C_4b)
    (hE1 : 4 * Ksp ≤ E_4b) (hE2 : 4 * Kmem ≤ E_4b) (hE3 : 4 * Ksym ≤ E_4b) (hE4 : 4 * Kca ≤ E_4b)
    (hF1 : 4 * Kpst ≤ F_4b) (hF2 : 4 * Kr ≤ F_4b) (hF3 : 5 * KsepB ≤ F_4b)
    (hF4 : 4 * Kbfs ≤ F_4b) (hF5 : 18 * Ksp + 4 ≤ F_4b)
    (hF6 : 4 * Kr + 18 * Kmem + 4 ≤ F_4b) (hF7 : 18 * Ksym ≤ F_4b)
    (hF8 : 4 * Ksub ≤ F_4b) (hF9 : 18 * Kca ≤ F_4b)
    {c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : ℕ}
    (hc1 : c1 ≤ Kpst * X₀ ^ (4 * Kpst))
    (hc2 : c2 ≤ Kr * X₀ ^ (4 * Kr))
    (hc3 : c3 ≤ KsepB * X₀ ^ (5 * KsepB))
    (hc4 : c4 ≤ Kbfs * X₀ ^ (4 * Kbfs))
    (hc5 : c5 ≤ Ksp * 2 ^ ((4 * Ksp) * r₀) * X₀ ^ (18 * Ksp + 4))
    (hc6 : c6 ≤ (2 * Kr + 3 * Kmem) * 2 ^ ((4 * Kmem) * r₀) * X₀ ^ (4 * Kr + 18 * Kmem + 4))
    (hc7 : c7 ≤ Ksym * 2 ^ ((4 * Ksym) * r₀) * X₀ ^ (18 * Ksym))
    (hc8 : c8 ≤ Ksub * X₀ ^ (4 * Ksub))
    (hc9 : c9 ≤ Kbfs * X₀ ^ (4 * Kbfs))
    (hc10 : c10 ≤ Kca * 2 ^ ((4 * Kca) * r) * X₀ ^ (18 * Kca)) :
    c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 ≤ C_4b * 2 ^ (E_4b * r) * X₀ ^ F_4b := by
  set P := 2 ^ (E_4b * r) * X₀ ^ F_4b
  have hp1 : 1 ≤ 2 ^ (E_4b * r) := Nat.one_le_two_pow
  have hpowP : ∀ {f0 : ℕ}, f0 ≤ F_4b → X₀ ^ f0 ≤ P := fun {f0} hf =>
    (Nat.one_mul (X₀ ^ f0)).symm.le.trans (Nat.mul_le_mul hp1 (Nat.pow_le_pow_right hX1 hf))
  have h1 : c1 ≤ Kpst * P := hc1.trans (Nat.mul_le_mul_left Kpst (hpowP hF1))
  have h2 : c2 ≤ Kr * P := hc2.trans (Nat.mul_le_mul_left Kr (hpowP hF2))
  have h3 : c3 ≤ KsepB * P := hc3.trans (Nat.mul_le_mul_left KsepB (hpowP hF3))
  have h4 : c4 ≤ Kbfs * P := hc4.trans (Nat.mul_le_mul_left Kbfs (hpowP hF4))
  have h5 : c5 ≤ Ksp * P := by
    have hE5 : 2 ^ ((4 * Ksp) * r₀) ≤ 2 ^ (E_4b * r) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul hE1 hr0_r)
    have hF5' : X₀ ^ (18 * Ksp + 4) ≤ X₀ ^ F_4b := Nat.pow_le_pow_right hX1 hF5
    exact (hc5.trans_eq (mul_assoc _ _ _)).trans (Nat.mul_le_mul_left Ksp (Nat.mul_le_mul hE5 hF5'))
  have h6 : c6 ≤ (2 * Kr + 3 * Kmem) * P := by
    have hE6 : 2 ^ ((4 * Kmem) * r₀) ≤ 2 ^ (E_4b * r) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul hE2 hr0_r)
    have hF6' : X₀ ^ (4 * Kr + 18 * Kmem + 4) ≤ X₀ ^ F_4b := Nat.pow_le_pow_right hX1 hF6
    exact (hc6.trans_eq (mul_assoc _ _ _)).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hE6 hF6'))
  have h7 : c7 ≤ Ksym * P := by
    have hE7 : 2 ^ ((4 * Ksym) * r₀) ≤ 2 ^ (E_4b * r) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul hE3 hr0_r)
    have hF7' : X₀ ^ (18 * Ksym) ≤ X₀ ^ F_4b := Nat.pow_le_pow_right hX1 hF7
    exact (hc7.trans_eq (mul_assoc _ _ _)).trans (Nat.mul_le_mul_left Ksym (Nat.mul_le_mul hE7 hF7'))
  have h8 : c8 ≤ Ksub * P := hc8.trans (Nat.mul_le_mul_left Ksub (hpowP hF8))
  have h9 : c9 ≤ Kbfs * P := hc9.trans (Nat.mul_le_mul_left Kbfs (hpowP hF4))
  have h10 : c10 ≤ Kca * P := by
    have hE10 : 2 ^ ((4 * Kca) * r) ≤ 2 ^ (E_4b * r) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right r hE4)
    have hF10' : X₀ ^ (18 * Kca) ≤ X₀ ^ F_4b := Nat.pow_le_pow_right hX1 hF9
    exact (hc10.trans_eq (mul_assoc _ _ _)).trans (Nat.mul_le_mul_left Kca (Nat.mul_le_mul hE10 hF10'))
  calc c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10
      ≤ Kpst * P + Kr * P + KsepB * P + Kbfs * P + Ksp * P +
          (2 * Kr + 3 * Kmem) * P + Ksym * P + Ksub * P + Kbfs * P + Kca * P := by omega
    _ = (Kpst + Kr + KsepB + Kbfs + Ksp + (2 * Kr + 3 * Kmem) + Ksym + Ksub + Kbfs + Kca) * P := by ring
    _ ≤ C_4b * P := Nat.mul_le_mul_right P hC
    _ = C_4b * 2 ^ (E_4b * r) * X₀ ^ F_4b := (mul_assoc _ _ _).symm

private lemma sub4b_arg_20k_le {R X₃ a₁ a₂ a₃ a₄ a₅ a₆ : ℕ}
    (hR : 1 ≤ R) (h1 : a₁ ≤ X₃) (h2 : a₂ ≤ R * (9000 * X₃)) (h3 : a₃ ≤ R * (500 * X₃))
    (h4 : a₄ ≤ X₃) (h5 : a₅ ≤ X₃) (h6 : a₆ ≤ X₃) :
    a₁ + a₂ + a₃ + a₄ + a₅ + a₆ ≤ R * (20000 * X₃) := by
  calc a₁ + a₂ + a₃ + a₄ + a₅ + a₆
      ≤ 1 * X₃ + R * (9000 * X₃) + R * (500 * X₃) + 1 * X₃ + 1 * X₃ + 1 * X₃ := by omega
    _ ≤ R * X₃ + R * (9000 * X₃) + R * (500 * X₃) + R * X₃ + R * X₃ + R * X₃ := by gcongr
    _ = R * (9504 * X₃) := by ring
    _ ≤ R * (20000 * X₃) := by gcongr; omega

private lemma sub4b_comb_arg_le {R X₃ m s1 s2 d1 d2 t infa : ℕ}
    (hR : 1 ≤ R) (hm : m ≤ X₃)
    (hs1 : s1 ≤ R * (8400 * X₃)) (hs2 : s2 ≤ R * (8400 * X₃))
    (hd1 : d1 ≤ R * (400 * X₃)) (hd2 : d2 ≤ R * (400 * X₃))
    (ht : t ≤ X₃) (hi : infa ≤ X₃) :
    m + s1 + s2 + d1 + d2 + t + infa ≤ R * (20000 * X₃) := by
  calc m + s1 + s2 + d1 + d2 + t + infa
      ≤ 1 * X₃ + R * (8400 * X₃) + R * (8400 * X₃) + R * (400 * X₃) + R * (400 * X₃) + 1 * X₃ + 1 * X₃ := by omega
    _ ≤ R * X₃ + R * (8400 * X₃) + R * (8400 * X₃) + R * (400 * X₃) + R * (400 * X₃) + R * X₃ + R * X₃ := by gcongr
    _ = R * (17603 * X₃) := by ring
    _ ≤ R * (20000 * X₃) := by gcongr; omega

private lemma sub4b_sum9_le {c1 c2 r1 c3 c4_1 c4_2 c5 c6 c7 c8 B : ℕ}
    (h : c1 + c2 + c3 + (c4_1 + c4_2) + c5 + c6 + c7 + c8 + 0 + 0 ≤ B) :
    c1 + (c2 + (r1 + (c3 + (c4_1 + (c4_2 + (c5 + (c6 + (c7 + c8)))))))) ≤ B + r1 := by
  omega

private lemma sub4b_sum12_le {c1 c2 r1 c3 c4_1 c4_2 c5 c6 c7 c8 r2 c9_1 c9_2 c10 B : ℕ}
    (h : c1 + c2 + c3 + (c4_1 + c4_2) + c5 + c6 + c7 + c8 + (c9_1 + c9_2) + c10 ≤ B) :
    c1 + (c2 + (r1 + (c3 + (c4_1 + (c4_2 + (c5 + (c6 + (c7 + (c8 + (r2 + (c9_1 + (c9_2 + c10)))))))))))) ≤
      B + (r1 + r2) := by
  omega

end Subcase4bHelpers

/-! ## 2. Specification and recursive cost bound for `subcase4bInvP` -/

section Subcase4bSpec

private lemma subgroup_relIndex_congr {G : Type*} [Group G] {A A' B B' : Subgroup G}
    (hA : A = A') (hB : B = B') : A.relIndex B = A'.relIndex B' := by
  subst hA; subst hB; rfl

set_option maxHeartbeats 600000 in
theorem subcase4bInvP_spec_and_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ C_4b E_4b F_4b : ℕ,
      ∀ (C_rec E F : ℕ) (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f) (M_amb : ℕ)
        (rec : List (Perm (Fin f.natDegree)) → List (Perm (Fin f.natDegree)) →
          List (Fin f.natDegree) → GProg (SLP f.natDegree))
        (pts b0 : List (Fin f.natDegree)) (rest : List (List (Fin f.natDegree)))
        (g'Reds uReds g'B0Gens uB0Gens : List (Perm (Fin f.natDegree)))
        (orbU : List (Fin (b0 :: rest).length × Perm (Fin f.natDegree)))
        (G'_B0 : Subgroup (Perm (Fin f.natDegree))),
        1 ≤ E →
        GoodInput f a ℓ → 0 < f.natDegree →
        NormalSubInvInput f ℓ M_amb g'Reds uReds pts →
        g'Reds.length ≤ f.natDegree * f.natDegree →
        uReds.length ≤ f.natDegree * f.natDegree →
        IsPtsBlockSystem pts (b0 :: rest) (genGroup g'Reds) →
        2 ≤ (b0 :: rest).length →
        2 ≤ b0.length →
        b0.length * (b0 :: rest).length = pts.length →
        (∀ b ∈ (b0 :: rest), b.length ≤ f.natDegree) →
        (∀ g, g ∈ G'_B0 ↔ g ∈ genGroup g'Reds ∧
          blockPermOf (b0 :: rest) g ⟨0, Nat.zero_lt_succ _⟩ = ⟨0, Nat.zero_lt_succ _⟩) →
        genGroup g'B0Gens = G'_B0 →
        g'B0Gens.length ≤ f.natDegree * f.natDegree →
        genGroup uB0Gens = genGroup uReds ⊓ G'_B0 →
        uB0Gens.length ≤ f.natDegree * f.natDegree →
        ¬ genGroup (g'B0Gens.map (restrictPerm b0)) ≤ genGroup (uB0Gens.map (restrictPerm b0)) →
        (orbU.map Prod.fst).Nodup →
        (∀ p ∈ orbU, p.2 ∈ genGroup uReds ∧
          blockPermOf (b0 :: rest) p.2 ⟨0, Nat.zero_lt_succ _⟩ = p.1) →
        (∀ i : Fin (b0 :: rest).length, ∃ p ∈ orbU, p.1 = i) →
        IsLeftTransversal (genGroup uReds) (genGroup uReds ⊓ G'_B0) (orbU.map Prod.snd) →
        (∀ (g' u' : List (Perm (Fin f.natDegree))) (pts' : List (Fin f.natDegree)),
          (pts'.length < pts.length ∧
            (genGroup u').relIndex (genGroup g') ≤ (genGroup uReds).relIndex (genGroup g'Reds)) ∨
            (pts'.length = pts.length ∧
              2 * (genGroup u').relIndex (genGroup g') ≤ (genGroup uReds).relIndex (genGroup g'Reds)) →
          NormalSubInvInput f ℓ M_amb g' u' pts' →
          g'.length ≤ f.natDegree * f.natDegree →
          u'.length ≤ f.natDegree * f.natDegree →
          NormalSubInvOut f ℓ M_amb g' u' pts' ((rec g' u' pts').run O) ∧
          (rec g' u' pts').cost O ≤
            C_rec * (genGroup u').relIndex (genGroup g') * 2 ^ (E * pts'.length) *
              (M_amb + inSize f a + 2) ^ F) →
        NormalSubInvOut f ℓ M_amb g'Reds uReds pts
          ((subcase4bInvP f a M_amb rec pts b0 rest g'Reds uReds g'B0Gens uB0Gens orbU).run O) ∧
        8 * (subcase4bInvP f a M_amb rec pts b0 rest g'Reds uReds g'B0Gens uB0Gens orbU).cost O ≤
          8 * (C_4b * 2 ^ (E_4b * pts.length) * (M_amb + inSize f a + 2) ^ F_4b) +
          5 * (C_rec * (genGroup uReds).relIndex (genGroup g'Reds) *
            2 ^ (E * pts.length) * (M_amb + inSize f a + 2) ^ F) := by
  obtain ⟨Kpst, hKpst⟩ := cost_pointStabChainP hO
  obtain ⟨Kr, hKr⟩ := cost_simsReduceP hO
  obtain ⟨KsepB, hKsepB⟩ := cost_sepBlockProdsP hO hA
  obtain ⟨Kbfs, hKbfs⟩ := cost_stabChain_cosetBFS_memChain_le hO
  obtain ⟨Ksp, hKsp⟩ := cost_sepPairsRelabelP hO hA
  obtain ⟨Kmem, hKmem⟩ := cost_subcase4bMemW'P_le hO hA
  obtain ⟨Ksym, hKsym⟩ := cost_symmetrizeSLPP hO hA
  obtain ⟨Ksub, hKsub⟩ := cost_isSubgroupGenP hO
  obtain ⟨Kca, hKca⟩ := cost_combineSLPsAddP hO hA
  let C_4b : ℕ :=
    Kpst + Kr + KsepB + Kbfs + Ksp + (2 * Kr + 3 * Kmem) + Ksym + Ksub + Kbfs + Kca
  let E_4b : ℕ := max (4 * Ksp) (max (4 * Kmem) (max (4 * Ksym) (4 * Kca)))
  let F_4b : ℕ := max (4 * Kpst) (max (4 * Kr) (max (5 * KsepB) (max (4 * Kbfs)
    (max (18 * Ksp + 4) (max (4 * Kr + 18 * Kmem + 4)
      (max (18 * Ksym) (max (4 * Ksub) (18 * Kca))))))))
  refine ⟨C_4b, E_4b, F_4b, fun C_rec E F f a ℓ M_amb rec pts b0 rest g'Reds uReds
      g'B0Gens uB0Gens orbU G'_B0 hE hg _hn hIn hg'len hulen hIs h2B hb0_len hB_mul hBall_len
      hG'B0_def hg'B0_eq hg'B0_len huB0_eq huB0_len hNot4a horbU_nd horbU_val horbU_cov horbU_tr
      hrec => ?_⟩
  let n := f.natDegree
  let B := b0 :: rest
  let r := pts.length
  let r₀ := b0.length
  let d := B.length
  let B_amb := 10 * n + 4 * Nat.size (M_amb + 2) + 20
  set X₀ := M_amb + inSize f a + 2
  have hX1 : 1 ≤ X₀ := by omega
  have hX2 : 2 ≤ X₀ := by omega
  have hn_in : n ≤ inSize f a := natDegree_le_inSize f a
  have hn_X : n ≤ X₀ := hn_in.trans (by omega)
  have hM_X : M_amb + 2 ≤ X₀ := by dsimp only [X₀]; omega
  have h4_X : 4 ≤ X₀ ^ 2 := (Nat.mul_le_mul hX2 hX2).trans_eq (sq X₀).symm
  have hsq_n : n * n ≤ X₀ ^ 2 := (Nat.mul_le_mul hn_X hn_X).trans_eq (sq X₀).symm
  have hr_le_n : r ≤ n := by simpa [r, Fintype.card_fin] using hIn.2.1.length_le_card
  have hr0_le_n : r₀ ≤ n := hBall_len b0 List.mem_cons_self
  have hd_le_r : d ≤ r := by
    calc d = 1 * d := (one_mul d).symm
      _ ≤ r₀ * d := Nat.mul_le_mul_right d (by omega)
      _ = r := hB_mul
  have hd_le_n : d ≤ n := hd_le_r.trans hr_le_n
  have hr0_r : r₀ ≤ r := by
    calc r₀ = r₀ * 1 := (mul_one r₀).symm
      _ ≤ r₀ * d := Nat.mul_le_mul_left r₀ (Nat.le_trans (by decide : 1 ≤ 2) h2B)
      _ = r := hB_mul
  have hr0_add2 : r₀ + 2 ≤ r := by
    have h2r0 : 2 * r₀ ≤ r := by
      calc 2 * r₀ ≤ d * r₀ := Nat.mul_le_mul_right r₀ h2B
        _ = r₀ * d := mul_comm d r₀
        _ = r := hB_mul
    omega
  have hr0_lt_r : r₀ < r := by omega
  have hG'Gal : genGroup g'Reds ≤ GalLab f ℓ := hIn.2.2.1
  have hUG' : genGroup uReds ≤ genGroup g'Reds := hIn.2.2.2.1
  have hU_gal_mul : (genGroup uReds).relIndex (GalLab f ℓ) * pts.length ≤ M_amb := hIn.2.2.2.2.1
  have hU_gal : (genGroup uReds).relIndex (GalLab f ℓ) ≤ M_amb := normalSubInvInput_u_relIndex_gal hIn
  have hU_G' : (genGroup uReds).relIndex (genGroup g'Reds) ≤ M_amb := normalSubInvInput_u_relIndex_g hIn
  have hUNorm : ∀ g ∈ genGroup g'Reds, ∀ u ∈ genGroup uReds, g * u * g⁻¹ ∈ genGroup uReds :=
    hIn.2.2.2.2.2.1
  have hG'pts : ∀ g ∈ genGroup g'Reds, ∀ x ∈ pts, g x ∈ pts := hIn.2.2.2.2.2.2.1
  have hfixKer : genGroup g'Reds ⊓ fixKer (.star pts) ≤ genGroup uReds := hIn.2.2.2.2.2.2.2
  have hU_trans : ∀ i : Fin B.length,
      ∃ u ∈ genGroup uReds, blockPermOf B u ⟨0, Nat.zero_lt_succ _⟩ = i := by
    intro i
    obtain ⟨p, hp, rfl⟩ := horbU_cov i
    exact ⟨p.2, horbU_val p hp⟩
  obtain ⟨horbU_len, _⟩ := orbU_length_eq_and_pairs horbU_nd horbU_cov
  let tildeUB0 : Subgroup (Perm (Fin n)) :=
    (genGroup uReds ⊓ G'_B0) ⊔ (G'_B0 ⊓ fixKer (.star b0))
  have hb4b := subcase4_b0_facts hIs hG'pts hUG' hUNorm hG'B0_def hU_trans rfl hB_mul
    hU_G' hG'Gal hU_gal_mul horbU_tr horbU_len
  obtain ⟨hb0_ne, hb0_nd, hb0_pts, hG'B0_pts, htilde_le, htilde_norm, hfix_b0_le,
    _, _, htilde_G'B0, htilde_gal⟩ := hb4b
  have hrest := subcase4_b0_restrict_iff hb0_nd hG'B0_pts inf_le_right rfl rfl rfl
    hg'B0_eq huB0_eq
  have htUB0_ne : tildeUB0 ≠ G'_B0 := hrest.2 hNot4a
  have hG'B0_le : G'_B0 ≤ genGroup g'Reds := fun g hg => ((hG'B0_def g).1 hg).1
  have hG'B0_gal : G'_B0 ≤ GalLab f ℓ := hG'B0_le.trans hG'Gal
  have h2_q1 : 2 ≤ tildeUB0.relIndex G'_B0 := two_le_relIndex_of_lt htilde_le htUB0_ne
  -- Step 1: pointStabChainP & simsReduceP for tildeUB0Gens
  set jGens := (pointStabChainP n g'B0Gens b0).run O
  have hj_spec := pointStabChainP_spec O n g'B0Gens b0
  have hj_eq : genGroup jGens = G'_B0 ⊓ fixKer (.star b0) := by
    change genGroup ((pointStabChainP n g'B0Gens b0).run O) = _
    rw [hj_spec.1, hg'B0_eq, fixKer_star_eq_iInf_stabilizer]
  have hj_len : jGens.length ≤ n * n := hj_spec.2
  set tildeUB0Gens := (simsReduceP (uB0Gens ++ jGens)).run O
  have htu_sims := simsReduceP_spec O (uB0Gens ++ jGens)
  have htildeUB0_eq : genGroup tildeUB0Gens = tildeUB0 := by
    change genGroup ((simsReduceP (uB0Gens ++ jGens)).run O) = _
    rw [htu_sims.1, genGroup_append_eq, huB0_eq, hj_eq]
  have htildeUB0_len : tildeUB0Gens.length ≤ n * n := htu_sims.2
  have hc1_pst : (pointStabChainP n g'B0Gens b0).cost O ≤ Kpst * X₀ ^ (4 * Kpst) := by
    refine (hKpst n g'B0Gens b0).trans (Nat.mul_le_mul_left Kpst ?_)
    have harg : n + g'B0Gens.length + b0.length + 2 ≤ X₀ ^ 4 := by
      have hb0_sq : b0.length ≤ X₀ ^ 2 :=
        (hr0_le_n.trans hn_X).trans (le_self_pow₀ hX1 (by decide))
      have h4 := four_terms_sq_le_pow4 hX2 (hg'B0_len.trans hsq_n) hb0_sq
      have hn2 : n + 2 ≤ X₀ := by omega
      omega
    exact (Nat.pow_le_pow_left harg Kpst).trans (by rw [← pow_mul])
  have hc2_sims : (simsReduceP (uB0Gens ++ jGens)).cost O ≤ Kr * X₀ ^ (4 * Kr) := by
    refine (hKr n (uB0Gens ++ jGens)).trans (Nat.mul_le_mul_left Kr ?_)
    have harg : n + (uB0Gens ++ jGens).length + 2 ≤ X₀ ^ 4 := by
      simp only [List.length_append]
      have hn2 : n + 2 ≤ X₀ := by omega
      have hsq : X₀ ≤ X₀ ^ 2 := le_self_pow₀ hX1 (by decide)
      calc n + (uB0Gens.length + jGens.length) + 2
          = (n + 2) + (uB0Gens.length + jGens.length) := by omega
        _ ≤ X₀ ^ 2 + (X₀ ^ 2 + X₀ ^ 2) :=
            Nat.add_le_add (hn2.trans hsq) (Nat.add_le_add (huB0_len.trans hsq_n) (hj_len.trans hsq_n))
        _ ≤ 4 * X₀ ^ 2 := by omega
        _ ≤ X₀ ^ 2 * X₀ ^ 2 := Nat.mul_le_mul_right _ h4_X
        _ = X₀ ^ 4 := by ring
    exact (Nat.pow_le_pow_left harg Kr).trans (by rw [← pow_mul])
  -- Step 2: First recursive call w₁ ← rec g'B0Gens tildeUB0Gens b0
  have hb0_in : NormalSubInvInput f ℓ M_amb g'B0Gens tildeUB0Gens b0 := by
    refine ⟨hb0_ne, hb0_nd, hg'B0_eq ▸ hG'B0_gal, ?_, ?_, ?_, ?_, ?_⟩
    · rw [htildeUB0_eq, hg'B0_eq]; exact htilde_le
    · rw [htildeUB0_eq]; exact htilde_gal
    · rw [htildeUB0_eq, hg'B0_eq]; exact htilde_norm
    · rw [hg'B0_eq]; exact hG'B0_pts
    · rw [htildeUB0_eq, hg'B0_eq]; exact hfix_b0_le
  have hrel_q1 : (genGroup tildeUB0Gens).relIndex (genGroup g'B0Gens) = tildeUB0.relIndex G'_B0 :=
    subgroup_relIndex_congr htildeUB0_eq hg'B0_eq
  have hq1_le_q : tildeUB0.relIndex G'_B0 ≤ (genGroup uReds).relIndex (genGroup g'Reds) := htilde_G'B0
  have hw1_res := hrec g'B0Gens tildeUB0Gens b0 (Or.inl ⟨hr0_lt_r, by rw [hrel_q1]; exact hq1_le_q⟩)
    hb0_in hg'B0_len htildeUB0_len
  set w₁ := (rec g'B0Gens tildeUB0Gens b0).run O
  obtain ⟨hw1W, hw1V_b0, hw1CB, hw1G, hw1D, hw1Stab⟩ := hw1_res.1
  have hq1_le_M : (genGroup tildeUB0Gens).relIndex (genGroup g'B0Gens) ≤ M_amb := by
    rw [hrel_q1]; exact hq1_le_q.trans hU_G'
  have hw1_sd := slp_size_deg_le_of_out (a := a) (r := r₀) hq1_le_M hw1CB hw1G hw1D
  have hw1G' : w₁.gates.length + 3 ≤ 400 * tildeUB0.relIndex G'_B0 * 16 ^ r₀ * (n + 2) := by
    rw [← hrel_q1]; exact hw1G
  have hw1D' : w₁.deg ≤ 400 * tildeUB0.relIndex G'_B0 * 16 ^ r₀ * (n + 2) := by
    rw [← hrel_q1]; exact hw1D
  have hw1Stab' : ∀ g ∈ G'_B0, slpVal ℓ (w₁.relabel g) = slpVal ℓ w₁ ↔ g ∈ tildeUB0 := by
    intro g hg'; rw [← hg'B0_eq] at hg'; rw [← htildeUB0_eq]; exact hw1Stab g hg'
  -- Step 3: sepBlockProdsP & sb0
  set c₀ := (sepBlockProdsP f a (B.length * B.length * M_amb + B.length) B).run O
  have hc0_spec := sepBlockProdsP_spec hO hg hIs hG'pts hG'Gal hUG' hU_gal
  have hc0_abs : c₀.natAbs ≤ n ^ 3 :=
    Int.ofNat_le.1 (by rw [Int.natAbs_of_nonneg hc0_spec.1]; exact hc0_spec.2.1)
  let sb0 := blockProdAtSLP n c₀ b0
  have hsb0_sp := blockProdAtSLP_spec.{0} n c₀ b0
  have hsb0_vars : sb0.VarsIn pts :=
    SLP.varsIn_mono (fun x hx => hb0_pts x hx) (blockProdAtSLP_varsIn c₀ b0)
  have hsb0_cb : sb0.ConstBitsLe B_amb := by
    have hbit0 : bitLen c₀ ≤ B_amb := by
      have h1 := bitLen_constBound_of_n_cube (M := M_amb) hc0_abs
      rwa [Int.natAbs_of_nonneg hc0_spec.1] at h1
    exact blockProdAtSLP_constBitsLe hbit0 (by omega) b0
  have hsb0_cbit : bitLen c₀ ≤ n ^ 3 + 1 := by
    unfold bitLen
    have h1 : c₀.natAbs.size ≤ c₀.natAbs := Nat.size_le.2 Nat.lt_two_pow_self
    omega
  have hsb0_size : sb0.size ≤ 16 * X₀ ^ 3 := by
    rw [hsb0_sp.2.2.2.2]
    have hb1 : bitLen 1 = 2 := by unfold bitLen; simp [Nat.size]
    rw [hb1]
    exact sub4b_sb0_size_le (hr0_le_n.trans hn_X) hsb0_cbit hn_X hX1
  have hc3_sepB : (sepBlockProdsP f a (B.length * B.length * M_amb + B.length) B).cost O ≤
      KsepB * X₀ ^ (5 * KsepB) := by
    refine (hKsepB f a _ B hBall_len).trans (Nat.mul_le_mul_left KsepB ?_)
    have harg : B.length * B.length * M_amb + B.length + B.length + inSize f a + 2 ≤ X₀ ^ 5 := by
      have hd_X : d ≤ X₀ := hd_le_n.trans hn_X
      have hdM : d * d * M_amb ≤ X₀ ^ 3 := by
        calc d * d * M_amb ≤ X₀ * X₀ * X₀ := by gcongr; omega
          _ = X₀ ^ 3 := by ring
      have hX3 : X₀ ≤ X₀ ^ 3 := le_self_pow₀ hX1 (by decide)
      calc d * d * M_amb + d + d + inSize f a + 2 ≤ X₀ ^ 3 + 3 * X₀ := by omega
        _ ≤ X₀ ^ 3 + 3 * X₀ ^ 3 := by gcongr
        _ = 4 * X₀ ^ 3 := by ring
        _ ≤ X₀ ^ 2 * X₀ ^ 3 := Nat.mul_le_mul_right _ h4_X
        _ = X₀ ^ 5 := by ring
    exact (Nat.pow_le_pow_left harg KsepB).trans (by rw [← pow_mul])
  -- Step 4: stabChainP + cosetSubgroupBFSP for tsB0
  set tildeUChain := (stabChainP n tildeUB0Gens).run O
  have hmem_tU : ∀ g ∈ G'_B0, (memChainP tildeUChain g).run O = true ↔ g ∈ tildeUB0 := fun g _ => by
    rw [run_memChainP]
    have hch := stabChain_spec n tildeUB0Gens
    exact memChain_iff (by simpa [tildeUChain, run_stabChainP, htildeUB0_eq] using hch) g
  set bfsB0 := (cosetSubgroupBFSP n g'B0Gens (fun g => memChainP tildeUChain g) M_amb).run O
  let tsB0 := bfsB0.2
  have hbfsB0_spec := cosetSubgroupBFSP_spec O g'B0Gens (fun g => memChainP tildeUChain g) M_amb
    tildeUB0 (hg'B0_eq ▸ htilde_le) (fun g hg' => hmem_tU g (hg'B0_eq ▸ hg'))
    (hg'B0_eq ▸ (hq1_le_q.trans hU_G'))
  have htsB0_tr : IsLeftTransversal G'_B0 tildeUB0 tsB0 := hg'B0_eq ▸ hbfsB0_spec.2.2.1
  have htsB0_len_eq : tsB0.length = tildeUB0.relIndex G'_B0 :=
    isLeftTransversal_length_eq htilde_le htsB0_tr
  have htsB0_le_M : tsB0.length ≤ M_amb := htsB0_len_eq ▸ hq1_le_q.trans hU_G'
  have htsB0_le_X : tsB0.length ≤ X₀ := htsB0_le_M.trans (by omega)
  have hc4_bfsB0 : (do
      let tildeUChain ← stabChainP n tildeUB0Gens
      cosetSubgroupBFSP n g'B0Gens (fun g => memChainP tildeUChain g) M_amb).cost O ≤
      Kbfs * X₀ ^ (4 * Kbfs) := by
    have h1 := hKbfs n M_amb g'B0Gens tildeUB0Gens
      (by rw [htildeUB0_eq, hg'B0_eq]; exact htilde_le)
      (by rw [htildeUB0_eq, hg'B0_eq]; exact hq1_le_q.trans hU_G')
    refine h1.trans (Nat.mul_le_mul_left Kbfs ?_)
    have harg : M_amb + n + g'B0Gens.length + tildeUB0Gens.length + 2 ≤ X₀ ^ 4 := by
      have h4 := four_terms_sq_le_pow4 hX2 (hg'B0_len.trans hsq_n) (htildeUB0_len.trans hsq_n)
      have hMn2 : M_amb + n + 2 ≤ X₀ := by dsimp only [X₀]; omega
      omega
    exact (Nat.pow_le_pow_left harg Kbfs).trans (by rw [← pow_mul])
  -- Step 5: pairList & μ ← findSepIntP 1 pairList.length ...
  let idx0 : Fin B.length := ⟨0, Nat.zero_lt_succ _⟩
  let uMoved := (orbU.filter fun p => p.1 != idx0).map Prod.snd
  let pairList := tsB0.flatMap fun t => uMoved.flatMap fun u => tsB0.map fun t' => (t, u * t')
  have huMoved_len : uMoved.length ≤ d := by
    simp only [uMoved, List.length_map]
    exact (List.length_filter_le _ orbU).trans horbU_len.le
  have hpair_len_mul : pairList.length ≤ d * M_amb * M_amb := by
    have h1 : pairList.length ≤ tsB0.length * (d * M_amb) := by
      refine list_flatMap_length_le tsB0 _ (d * M_amb) fun _ _ => ?_
      refine (list_flatMap_length_le uMoved _ M_amb fun _ _ => by simp [htsB0_le_M]).trans ?_
      exact Nat.mul_le_mul_right M_amb huMoved_len
    exact h1.trans ((Nat.mul_le_mul_right _ htsB0_le_M).trans_eq (by ring))
  have hpair_len_X3 : pairList.length ≤ X₀ ^ 3 := by
    calc pairList.length ≤ d * M_amb * M_amb := hpair_len_mul
      _ ≤ X₀ * X₀ * X₀ := by gcongr <;> omega
      _ = X₀ ^ 3 := by ring
  have hsep_ex := (subcase4b_mu_sep_exists hO hg rfl hIs hG'pts hG'Gal hUG' hU_gal
    hG'B0_def le_sup_left htilde_le horbU_nd horbU_val horbU_tr htsB0_tr hw1W hw1Stab'
    hc0_spec.2.2).2
  set testSep : ℤ → GProg Bool := fun m =>
    sepPairsRelabelP f a (B.length * M_amb) (slpAddConstMul w₁ sb0 m) pairList
  have hmu_spec := findSepIntP_spec O 1 pairList.length testSep hsep_ex
  set μ := (findSepIntP 1 pairList.length testSep).run O
  have hmu_bits : bitLen μ ≤ B_amb := by
    have hnat : μ.natAbs ≤ 1 + n * M_amb * M_amb := by
      have h1 : μ.natAbs ≤ 1 + pairList.length := by
        have hlo := hmu_spec.1
        have hhi := hmu_spec.2.1
        exact Int.ofNat_le.1 (by rw [Int.natAbs_of_nonneg (by omega)]; exact by simpa using hhi)
      exact h1.trans (Nat.add_le_add_left (hpair_len_mul.trans (by gcongr)) 1)
    exact bitLen_constBound_of_nat_mul hnat
  have hc5_mu : (findSepIntP 1 pairList.length testSep).cost O ≤
      Ksp * 2 ^ ((4 * Ksp) * r₀) * X₀ ^ (18 * Ksp + 4) := by
    have htest_cost : ∀ k : ℕ, k ≤ pairList.length →
        (testSep ((1 + k : ℕ) : ℤ)).cost O ≤ Ksp * 2 ^ ((4 * Ksp) * r₀) * X₀ ^ (18 * Ksp) := by
      intro k hk
      have hsp := slpAddConstMul_spec.{0} hw1W hsb0_sp.1 ((1 + k : ℕ) : ℤ)
      have hb_m : bitLen ((1 + k : ℕ) : ℤ) ≤ X₀ ^ 3 + 2 := by
        have hk3 : 1 + k ≤ X₀ ^ 3 + 1 := by omega
        have hsz : Nat.size (1 + k) ≤ 1 + k := Nat.size_le.2 Nat.lt_two_pow_self
        unfold bitLen; rw [Int.natAbs_natCast]; omega
      have hmeas := sub4b_w1'_meas_le (Nat.one_le_pow r₀ 16 (by decide)) hX1
        hw1_sd.1 hw1_sd.2 hsb0_size
        (hsb0_sp.2.2.2.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (hr0_le_n.trans hn_X)) 1))
        hb_m
      have harg : B.length * M_amb + slpMeasure (slpAddConstMul w₁ sb0 ((1 + k : ℕ) : ℤ)) +
          pairList.length + inSize f a + 2 ≤ 16 ^ r₀ * (20000 * X₀ ^ 3) := by
        have h16 : 1 ≤ 16 ^ r₀ := Nat.one_le_pow r₀ 16 (by decide)
        have h0 : 1 ≤ X₀ ^ 3 := Nat.one_le_pow 3 X₀ hX1
        have hsq : 1 ≤ X₀ ^ 2 := Nat.one_le_pow 2 X₀ hX1
        have hX3 : X₀ ^ 2 ≤ X₀ ^ 3 := Nat.pow_le_pow_right hX1 (by decide)
        have hBM : B.length * M_amb ≤ X₀ ^ 3 :=
          ((Nat.mul_le_mul (hd_le_n.trans hn_X) (by dsimp only [X₀]; omega)).trans_eq
            (sq X₀).symm).trans hX3
        have hsz : (slpAddConstMul w₁ sb0 ((1 + k : ℕ) : ℤ)).size ≤ 16 ^ r₀ * (9000 * X₀ ^ 3) := by
          rw [hsp.2.2.2.2]; exact hmeas.1
        have hdg : (slpAddConstMul w₁ sb0 ((1 + k : ℕ) : ℤ)).deg ≤ 16 ^ r₀ * (500 * X₀ ^ 3) :=
          hsp.2.2.2.1.trans (hmeas.2.trans (Nat.mul_le_mul_left (16 ^ r₀) (Nat.mul_le_mul_left 500 hX3)))
        have hlen3 : pairList.length ≤ X₀ ^ 3 := hpair_len_X3
        have hin3 : inSize f a + 2 ≤ X₀ ^ 3 := (by dsimp only [X₀]; omega : inSize f a + 2 ≤ X₀).trans
          (le_self_pow₀ hX1 (by decide))
        calc B.length * M_amb + slpMeasure (slpAddConstMul w₁ sb0 ((1 + k : ℕ) : ℤ)) +
              pairList.length + inSize f a + 2
            = B.length * M_amb + (slpAddConstMul w₁ sb0 ((1 + k : ℕ) : ℤ)).size +
              (slpAddConstMul w₁ sb0 ((1 + k : ℕ) : ℤ)).deg + pairList.length + 0 + (inSize f a + 2) := by
              unfold slpMeasure; omega
          _ ≤ 16 ^ r₀ * (20000 * X₀ ^ 3) :=
              sub4b_arg_20k_le h16 hBM hsz hdg hlen3 (Nat.zero_le _) hin3
      exact (hKsp f a (B.length * M_amb) _ pairList).trans
        ((Nat.mul_le_mul_left Ksp (scale_16r_x3_pow_le hX2 harg)).trans_eq (mul_assoc _ _ _).symm)
    have hc := cost_findSepIntP_le O 1 pairList.length _ testSep htest_cost
    have hlen_X4 : pairList.length + 1 ≤ X₀ ^ 4 := by
      have h0 : 1 ≤ X₀ ^ 3 := Nat.one_le_pow 3 X₀ hX1
      calc pairList.length + 1 ≤ X₀ ^ 3 + X₀ ^ 3 := Nat.add_le_add hpair_len_X3 h0
        _ = 2 * X₀ ^ 3 := by ring
        _ ≤ X₀ * X₀ ^ 3 := Nat.mul_le_mul_right _ hX2
        _ = X₀ ^ 4 := by ring
    calc (findSepIntP 1 pairList.length testSep).cost O
        ≤ (pairList.length + 1) * (Ksp * 2 ^ ((4 * Ksp) * r₀) * X₀ ^ (18 * Ksp)) := hc
      _ ≤ X₀ ^ 4 * (Ksp * 2 ^ ((4 * Ksp) * r₀) * X₀ ^ (18 * Ksp)) := Nat.mul_le_mul_right _ hlen_X4
      _ = Ksp * 2 ^ ((4 * Ksp) * r₀) * X₀ ^ (18 * Ksp + 4) := by rw [pow_add]; ring
  -- Properties of w'₁
  let w'₁ := slpAddConstMul w₁ sb0 μ
  have hw'1_sp := slpAddConstMul_spec.{0} hw1W hsb0_sp.1 μ
  have hw'1W : w'₁.WellFormed := hw'1_sp.1
  have hw'1V : w'₁.VarsIn pts :=
    slpAddConstMul_varsIn μ (SLP.varsIn_mono (fun x hx => hb0_pts x hx) hw1V_b0) hsb0_vars
  have hw'1CB : w'₁.ConstBitsLe B_amb := slpAddConstMul_constBitsLe hw1CB hsb0_cb hmu_bits
  have hw'1_meas : w'₁.size ≤ 16 ^ r₀ * (9000 * X₀ ^ 3) ∧ w'₁.deg ≤ 16 ^ r₀ * (500 * X₀ ^ 2) := by
    have hb_mu : bitLen μ ≤ X₀ ^ 3 + 2 := by
      have h1 : μ.natAbs ≤ X₀ ^ 3 + 1 := by
        have hlo := hmu_spec.1
        have hhi := hmu_spec.2.1
        have ha : μ.natAbs ≤ 1 + pairList.length :=
          Int.ofNat_le.1 (by rw [Int.natAbs_of_nonneg (by omega)]; exact by simpa using hhi)
        omega
      have hsz : μ.natAbs.size ≤ μ.natAbs := Nat.size_le.2 Nat.lt_two_pow_self
      unfold bitLen; omega
    have hm := sub4b_w1'_meas_le (Nat.one_le_pow r₀ 16 (by decide)) hX1
      hw1_sd.1 hw1_sd.2 hsb0_size
      (hsb0_sp.2.2.2.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (hr0_le_n.trans hn_X)) 1))
      hb_mu
    exact ⟨(hw'1_sp.2.2.2.2).symm ▸ hm.1, hw'1_sp.2.2.2.1.trans hm.2⟩
  -- Step 6: W' spec and cosetSubgroupBFSP
  have hW'_all := subcase4b_W'_spec hO hg rfl hIs hG'pts hG'Gal hUG' hU_gal hG'B0_def le_sup_left
    htilde_le htUB0_ne horbU_nd horbU_val horbU_cov horbU_tr htsB0_tr hw1W hw1Stab' hc0_spec.2.2
    μ hmu_spec.2.2
  obtain ⟨W', hW'G', hUW', _hW'B0, h2_W'G', hmul_W', hW'_mem, hW'_orb_tr, hW'_fix, hW'_diff⟩ := hW'_all
  have hW'_G'_idx : W'.relIndex (genGroup g'Reds) ≤ M_amb := by
    have hmul := Subgroup.relIndex_mul_relIndex (genGroup uReds) W' (genGroup g'Reds) hUW' hW'G'
    have h1 : W'.relIndex (genGroup g'Reds) ≤ (genGroup uReds).relIndex (genGroup g'Reds) := by
      rw [← hmul]; exact Nat.le_mul_of_pos_left _ (relIndex_pos' (genGroup uReds) W')
    exact h1.trans hU_G'
  have hW'_gal : W'.relIndex (GalLab f ℓ) ≤ M_amb := by
    have hmul := Subgroup.relIndex_mul_relIndex (genGroup uReds) W' (GalLab f ℓ)
      hUW' (hW'G'.trans hG'Gal)
    have h1 : W'.relIndex (GalLab f ℓ) ≤ (genGroup uReds).relIndex (GalLab f ℓ) := by
      rw [← hmul]; exact Nat.le_mul_of_pos_left _ (relIndex_pos' (genGroup uReds) W')
    exact h1.trans hU_gal
  set bfsW' := (cosetSubgroupBFSP n g'Reds (fun g => subcase4bMemW'P f a M_amb B orbU w'₁ g) M_amb).run O
  let w'Gens := bfsW'.1
  let tsG'W' := bfsW'.2
  have hbfsW'_spec := cosetSubgroupBFSP_spec O g'Reds
    (fun g => subcase4bMemW'P f a M_amb B orbU w'₁ g) M_amb W' hW'G' hW'_mem hW'_G'_idx
  have hw'Gens_eq : genGroup w'Gens = W' := hbfsW'_spec.1
  have hw'Gens_len : w'Gens.length ≤ n * n := hbfsW'_spec.2.1
  have htsG'W'_tr : IsLeftTransversal (genGroup g'Reds) W' tsG'W' := hbfsW'_spec.2.2.1
  have htsG'W'_hd : tsG'W'.head? = some 1 := hbfsW'_spec.2.2.2.1
  have htsG'W'_len_le : tsG'W'.length ≤ max M_amb 1 := hbfsW'_spec.2.2.2.2
  have htsG'W'_tail_len : tsG'W'.tail.length ≤ M_amb :=
    (isLeftTransversal_tail_length_le hW'G' htsG'W'_tr).trans hW'_G'_idx
  have hc6_bfsW' : (cosetSubgroupBFSP n g'Reds
      (fun g => subcase4bMemW'P f a M_amb B orbU w'₁ g) M_amb).cost O ≤
      (2 * Kr + 3 * Kmem) * 2 ^ ((4 * Kmem) * r₀) * X₀ ^ (4 * Kr + 18 * Kmem + 4) := by
    have hmem_cost : ∀ g : Perm (Fin n),
        (subcase4bMemW'P f a M_amb B orbU w'₁ g).cost O ≤
          Kmem * 2 ^ ((4 * Kmem) * r₀) * X₀ ^ (18 * Kmem) := fun g => by
      have harg : B.length * M_amb + w'₁.size + w'₁.deg + orbU.length + inSize f a + 2 ≤
          16 ^ r₀ * (20000 * X₀ ^ 3) := by
        have h16 : 1 ≤ 16 ^ r₀ := Nat.one_le_pow r₀ 16 (by decide)
        have h0 : 1 ≤ X₀ ^ 3 := Nat.one_le_pow 3 X₀ hX1
        have hX3 : X₀ ^ 2 ≤ X₀ ^ 3 := Nat.pow_le_pow_right hX1 (by decide)
        have hBM : B.length * M_amb ≤ X₀ ^ 3 :=
          ((Nat.mul_le_mul (hd_le_n.trans hn_X) (by dsimp only [X₀]; omega)).trans_eq
            (sq X₀).symm).trans hX3
        have horb3 : orbU.length ≤ X₀ ^ 3 := by
          have horbX : orbU.length ≤ X₀ := by rw [horbU_len]; exact hd_le_n.trans hn_X
          exact horbX.trans (le_self_pow₀ hX1 (by decide))
        have hin3 : inSize f a + 2 ≤ X₀ ^ 3 :=
          (by dsimp only [X₀]; omega : inSize f a + 2 ≤ X₀).trans (le_self_pow₀ hX1 (by decide))
        have hdg3 : w'₁.deg ≤ 16 ^ r₀ * (500 * X₀ ^ 3) :=
          hw'1_meas.2.trans (Nat.mul_le_mul_left (16 ^ r₀) (Nat.mul_le_mul_left 500 hX3))
        calc B.length * M_amb + w'₁.size + w'₁.deg + orbU.length + inSize f a + 2
            = B.length * M_amb + w'₁.size + w'₁.deg + orbU.length + 0 + (inSize f a + 2) := by omega
          _ ≤ 16 ^ r₀ * (20000 * X₀ ^ 3) :=
              sub4b_arg_20k_le h16 hBM hw'1_meas.1 hdg3 horb3 (Nat.zero_le _) hin3
      exact (hKmem f a M_amb B orbU w'₁ g).trans
        ((Nat.mul_le_mul_left Kmem (scale_16r_x3_pow_le hX2 harg)).trans_eq (mul_assoc _ _ _).symm)
    have hcos := cosetSubgroupBFSP_cost_le O g'Reds
      (fun g => subcase4bMemW'P f a M_amb B orbU w'₁ g) M_amb _ Kr (fun m gs => hKr m gs) hmem_cost
    exact hcos.trans (sub4b_bfs_w'_cost_le hX1 hX2 hn_X hM_X hg'len rfl)
  -- Step 7: zW' ← symmetrizeSLPP
  have hzW'_spec := subcase4b_symm_zW'_spec hO hg hG'Gal hW'G' hW'_gal hw'1W hw'1V
    (fun p hp x hx => hG'pts p.2 (hUG' (horbU_val p hp).1) x hx)
    hW'_orb_tr hW'_fix hW'_diff htsG'W'_tr htsG'W'_hd
  set zW' := (symmetrizeSLPP f a M_amb w'₁ (orbU.map Prod.snd) tsG'W').run O
  have hzW'_cb : zW'.ConstBitsLe B_amb := by
    have hbit : bitLen ((orbU.length * tsG'W'.tail.length : ℕ) : ℤ) ≤ B_amb := by
      have hnat : orbU.length * tsG'W'.tail.length ≤ 1 + n * M_amb * M_amb := by
        have horb_n : orbU.length ≤ n := by rw [horbU_len]; exact hd_le_n
        rcases Nat.eq_zero_or_pos M_amb with hM0 | hMp
        · have htl0 : tsG'W'.tail.length = 0 := by omega
          rw [htl0]; simp
        · calc orbU.length * tsG'W'.tail.length ≤ n * M_amb := Nat.mul_le_mul horb_n htsG'W'_tail_len
            _ ≤ n * M_amb * M_amb := Nat.le_mul_of_pos_right _ hMp
            _ ≤ 1 + n * M_amb * M_amb := Nat.le_add_left _ _
      exact bitLen_constBound_of_nat_mul hnat
    exact hzW'_spec.2.2.2.2.1 B_amb (by omega) hbit hw'1CB
  have hzW'_gd : zW'.gates.length + 3 ≤ 20 * tildeUB0.relIndex G'_B0 * 16 ^ r * (n + 2) ∧
      zW'.deg ≤ 20 * tildeUB0.relIndex G'_B0 * 16 ^ r * (n + 2) := by
    have hgd := sub4b_zW'_gates_deg_le h2B hb0_len hB_mul hr0_le_n (relIndex_pos' tildeUB0 G'_B0)
      hw1G' hw1D' hsb0_sp.2.2.1 hsb0_sp.2.2.2.1
    rw [hzW'_spec.2.2.1, horbU_len, hw'1_sp.2.2.1]
    refine ⟨hgd.1, hzW'_spec.2.2.2.1.trans ?_⟩
    rw [horbU_len]
    have hdeg_le : max 1 (max w'₁.deg 1 + 1) + d * (max w'₁.deg 1 + 1) ≤
        max 1 (max (max w₁.deg sb0.deg + 2) 1 + 1) +
          d * (max (max w₁.deg sb0.deg + 2) 1 + 1) := by
      have hw1d := hw'1_sp.2.2.2.1
      gcongr
    exact hdeg_le.trans hgd.2
  have hc7_sym : (symmetrizeSLPP f a M_amb w'₁ (orbU.map Prod.snd) tsG'W').cost O ≤
      Ksym * 2 ^ ((4 * Ksym) * r₀) * X₀ ^ (18 * Ksym) := by
    have harg : M_amb + w'₁.size + w'₁.deg + (orbU.map Prod.snd).length + tsG'W'.length + inSize f a + 2 ≤
        16 ^ r₀ * (20000 * X₀ ^ 3) := by
      have h16 : 1 ≤ 16 ^ r₀ := Nat.one_le_pow r₀ 16 (by decide)
      have hdg3 : w'₁.deg ≤ 16 ^ r₀ * (500 * X₀ ^ 3) :=
        hw'1_meas.2.trans (Nat.mul_le_mul_left (16 ^ r₀)
          (Nat.mul_le_mul_left 500 (Nat.pow_le_pow_right hX1 (by decide))))
      have horbX : (orbU.map Prod.snd).length ≤ X₀ := by
        rw [List.length_map, horbU_len]; exact hd_le_n.trans hn_X
      have htsX : tsG'W'.length ≤ X₀ := htsG'W'_len_le.trans (by omega)
      have hX3 : X₀ ≤ X₀ ^ 3 := le_self_pow₀ hX1 (by decide)
      have hMX3 : M_amb ≤ X₀ ^ 3 := (by dsimp only [X₀]; omega : M_amb ≤ X₀).trans hX3
      have hin3 : inSize f a + 2 ≤ X₀ ^ 3 := (by dsimp only [X₀]; omega : inSize f a + 2 ≤ X₀).trans hX3
      calc M_amb + w'₁.size + w'₁.deg + (orbU.map Prod.snd).length + tsG'W'.length + inSize f a + 2
          = M_amb + w'₁.size + w'₁.deg + (orbU.map Prod.snd).length + tsG'W'.length + (inSize f a + 2) := by omega
        _ ≤ 16 ^ r₀ * (20000 * X₀ ^ 3) :=
            sub4b_arg_20k_le h16 hMX3 hw'1_meas.1 hdg3 (horbX.trans hX3) (htsX.trans hX3) hin3
    exact (hKsym f a M_amb w'₁ hw'1W (orbU.map Prod.snd) tsG'W').trans
      ((Nat.mul_le_mul_left Ksym (scale_16r_x3_pow_le hX2 harg)).trans_eq (mul_assoc _ _ _).symm)
  -- Step 8: bW'eq ← isSubgroupGenP n w'Gens uReds
  have hc8_sub : (isSubgroupGenP n w'Gens uReds).cost O ≤ Ksub * X₀ ^ (4 * Ksub) := by
    refine (hKsub n w'Gens uReds).trans (Nat.mul_le_mul_left Ksub ?_)
    have harg : n + w'Gens.length + uReds.length + 2 ≤ X₀ ^ 4 := by
      have h4 := four_terms_sq_le_pow4 hX2 (hw'Gens_len.trans hsq_n) (hulen.trans hsq_n)
      have hn2 : n + 2 ≤ X₀ := by omega
      omega
    exact (Nat.pow_le_pow_left harg Ksub).trans (by rw [← pow_mul])
  -- Assemble program execution & cost split by bW'eq
  have hrun_eq : (subcase4bInvP f a M_amb rec pts b0 rest g'Reds uReds g'B0Gens uB0Gens orbU).run O =
      ((if (isSubgroupGenP n w'Gens uReds).run O then
        pure zW'
      else do
        let zSub ← rec w'Gens uReds pts
        let uChain ← stabChainP n uReds
        let bfs3 ← cosetSubgroupBFSP n g'Reds (fun g => memChainP uChain g) M_amb
        combineSLPsAddP f a M_amb zW' zSub bfs3.2.tail : GProg (SLP f.natDegree)).run O) := by
    simp only [subcase4bInvP, Prog.run_bind]
    rfl
  have hcost_eq : (subcase4bInvP f a M_amb rec pts b0 rest g'Reds uReds g'B0Gens uB0Gens orbU).cost O =
      (pointStabChainP n g'B0Gens b0).cost O +
      ((simsReduceP (uB0Gens ++ jGens)).cost O +
      ((rec g'B0Gens tildeUB0Gens b0).cost O +
      ((sepBlockProdsP f a (B.length * B.length * M_amb + B.length) B).cost O +
      ((stabChainP n tildeUB0Gens).cost O +
      ((cosetSubgroupBFSP n g'B0Gens (fun g => memChainP tildeUChain g) M_amb).cost O +
      ((findSepIntP 1 pairList.length testSep).cost O +
      ((cosetSubgroupBFSP n g'Reds (fun g => subcase4bMemW'P f a M_amb B orbU w'₁ g) M_amb).cost O +
      ((symmetrizeSLPP f a M_amb w'₁ (orbU.map Prod.snd) tsG'W').cost O +
      ((isSubgroupGenP n w'Gens uReds).cost O +
      ((if (isSubgroupGenP n w'Gens uReds).run O then
        (pure zW' : GProg (SLP f.natDegree))
      else do
        let zSub ← rec w'Gens uReds pts
        let uChain ← stabChainP n uReds
        let bfs3 ← cosetSubgroupBFSP n g'Reds (fun g => memChainP uChain g) M_amb
        combineSLPsAddP f a M_amb zW' zSub bfs3.2.tail).cost O)))))))))) := by
    simp only [subcase4bInvP, Prog.cost_bind]
    rfl
  have hc4_bfsB0' : (stabChainP n tildeUB0Gens).cost O +
      (cosetSubgroupBFSP n g'B0Gens (fun g => memChainP tildeUChain g) M_amb).cost O ≤
      Kbfs * X₀ ^ (4 * Kbfs) := by
    simpa only [Prog.cost_bind] using hc4_bfsB0
  have hE1_4b : 4 * Ksp ≤ E_4b := le_max_left _ _
  have hE2_4b : 4 * Kmem ≤ E_4b := (le_max_left _ _).trans (le_max_right _ _)
  have hE3_4b : 4 * Ksym ≤ E_4b := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hE4_4b : 4 * Kca ≤ E_4b := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hF1_4b : 4 * Kpst ≤ F_4b := le_max_left _ _
  have hF2_4b : 4 * Kr ≤ F_4b := (le_max_left _ _).trans (le_max_right _ _)
  have hF3_4b : 5 * KsepB ≤ F_4b := (le_max_left _ _).trans (le_max_right _ _ |>.trans (le_max_right _ _))
  have hF4_4b : 4 * Kbfs ≤ F_4b := (le_max_left _ _).trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _)))
  have hF5_4b : 18 * Ksp + 4 ≤ F_4b := (le_max_left _ _).trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _))))
  have hF6_4b : 4 * Kr + 18 * Kmem + 4 ≤ F_4b := (le_max_left _ _).trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _)))))
  have hF7_4b : 18 * Ksym ≤ F_4b := (le_max_left _ _).trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _))))))
  have hF8_4b : 4 * Ksub ≤ F_4b := (le_max_left _ _).trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _)))))))
  have hF9_4b : 18 * Kca ≤ F_4b := (le_max_right _ _).trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _)))))))
  cases hbW : (isSubgroupGenP n w'Gens uReds).run O with
  | true =>
    have hW'_le_U : W' ≤ genGroup uReds := by
      simpa [hw'Gens_eq] using (isSubgroupGenP_spec O n w'Gens uReds).1 hbW
    have hW'_eq_U : W' = genGroup uReds := le_antisymm hW'_le_U hUW'
    have hzW'_out : NormalSubInvOut f ℓ M_amb g'Reds uReds pts zW' := by
      refine ⟨hzW'_spec.1, hzW'_spec.2.1, hzW'_cb, ?_, ?_, fun g hg => ?_⟩
      · have h20 : 20 * tildeUB0.relIndex G'_B0 ≤ 400 * (genGroup uReds).relIndex (genGroup g'Reds) :=
          (Nat.mul_le_mul_left 20 hq1_le_q).trans (Nat.mul_le_mul_right _ (by decide))
        exact hzW'_gd.1.trans (Nat.mul_le_mul_right (n + 2) (Nat.mul_le_mul_right (16 ^ r) h20))
      · have h20 : 20 * tildeUB0.relIndex G'_B0 ≤ 400 * (genGroup uReds).relIndex (genGroup g'Reds) :=
          (Nat.mul_le_mul_left 20 hq1_le_q).trans (Nat.mul_le_mul_right _ (by decide))
        exact hzW'_gd.2.trans (Nat.mul_le_mul_right (n + 2) (Nat.mul_le_mul_right (16 ^ r) h20))
      · rw [← hW'_eq_U]; exact hzW'_spec.2.2.2.2.2 g hg
    have hres_out : NormalSubInvOut f ℓ M_amb g'Reds uReds pts
        ((subcase4bInvP f a M_amb rec pts b0 rest g'Reds uReds g'B0Gens uB0Gens orbU).run O) := by
      rw [hrun_eq, hbW]; simp only [↓reduceIte, Prog.run_pure']; exact hzW'_out
    refine ⟨hres_out, ?_⟩
    rw [hcost_eq, hbW]; simp only [↓reduceIte, Prog.cost_pure', add_zero]
    have hc1_rec : (rec g'B0Gens tildeUB0Gens b0).cost O ≤
        C_rec * tildeUB0.relIndex G'_B0 * 2 ^ (E * r₀) * X₀ ^ F := by
      rw [← hrel_q1]; exact hw1_res.2
    have hloc := sub4b_local_sum_le hX1 hr0_r (le_rfl : _ ≤ C_4b)
      hE1_4b hE2_4b hE3_4b hE4_4b
      hF1_4b hF2_4b hF3_4b hF4_4b hF5_4b hF6_4b hF7_4b hF8_4b hF9_4b
      hc1_pst hc2_sims hc3_sepB hc4_bfsB0' hc5_mu hc6_bfsW' hc7_sym hc8_sub
      (Nat.zero_le (Kbfs * X₀ ^ (4 * Kbfs)))
      (Nat.zero_le (Kca * 2 ^ ((4 * Kca) * r) * X₀ ^ (18 * Kca)))
    have hrec_bnd := sub4b_rec_true_cost hE hr0_add2 hq1_le_q hc1_rec
    have htot_le : (pointStabChainP n g'B0Gens b0).cost O +
        ((simsReduceP (uB0Gens ++ jGens)).cost O +
        ((rec g'B0Gens tildeUB0Gens b0).cost O +
        ((sepBlockProdsP f a (B.length * B.length * M_amb + B.length) B).cost O +
        ((stabChainP n tildeUB0Gens).cost O +
        ((cosetSubgroupBFSP n g'B0Gens (fun g => memChainP tildeUChain g) M_amb).cost O +
        ((findSepIntP 1 pairList.length testSep).cost O +
        ((cosetSubgroupBFSP n g'Reds (fun g => subcase4bMemW'P f a M_amb B orbU w'₁ g) M_amb).cost O +
        ((symmetrizeSLPP f a M_amb w'₁ (orbU.map Prod.snd) tsG'W').cost O +
         (isSubgroupGenP n w'Gens uReds).cost O)))))))) ≤
        C_4b * 2 ^ (E_4b * r) * X₀ ^ F_4b +
        (rec g'B0Gens tildeUB0Gens b0).cost O :=
      sub4b_sum9_le hloc
    calc 8 * _ ≤ 8 * (C_4b * 2 ^ (E_4b * r) * X₀ ^ F_4b) + 8 * (rec g'B0Gens tildeUB0Gens b0).cost O :=
          (Nat.mul_le_mul_left 8 htot_le).trans_eq (Nat.mul_add 8 _ _)
      _ ≤ 8 * (C_4b * 2 ^ (E_4b * r) * X₀ ^ F_4b) +
          5 * (C_rec * (genGroup uReds).relIndex (genGroup g'Reds) * 2 ^ (E * pts.length) * X₀ ^ F) :=
        Nat.add_le_add_left hrec_bnd _
  | false =>
    have hU_ne_W' : genGroup uReds ≠ W' := by
      intro heq
      have hT := (isSubgroupGenP_spec O n w'Gens uReds).2 (by rw [hw'Gens_eq, heq])
      rw [hbW] at hT; exact Bool.false_ne_true hT
    have h2_q2 : 2 ≤ (genGroup uReds).relIndex W' := two_le_relIndex_of_lt hUW' hU_ne_W'
    have hq_mul : (genGroup uReds).relIndex W' * W'.relIndex (genGroup g'Reds) =
        (genGroup uReds).relIndex (genGroup g'Reds) :=
      Subgroup.relIndex_mul_relIndex (genGroup uReds) W' (genGroup g'Reds) hUW' hW'G'
    have h2q2_q : 2 * (genGroup uReds).relIndex W' ≤ (genGroup uReds).relIndex (genGroup g'Reds) := by
      rw [← hq_mul, mul_comm 2 _]; exact Nat.mul_le_mul_left _ h2_W'G'
    have h2q1_q : 2 * tildeUB0.relIndex G'_B0 ≤ (genGroup uReds).relIndex (genGroup g'Reds) := by
      calc 2 * tildeUB0.relIndex G'_B0 ≤ (genGroup uReds).relIndex W' * tildeUB0.relIndex G'_B0 :=
            Nat.mul_le_mul_right _ h2_q2
        _ ≤ (genGroup uReds).relIndex (genGroup g'Reds) := hmul_W'
    have hrel_q2 : (genGroup uReds).relIndex (genGroup w'Gens) = (genGroup uReds).relIndex W' :=
      subgroup_relIndex_congr rfl hw'Gens_eq
    have h2q2_lt : 2 * (genGroup uReds).relIndex (genGroup w'Gens) ≤
        (genGroup uReds).relIndex (genGroup g'Reds) := by
      rw [hrel_q2]; exact h2q2_q
    have hW'_in : NormalSubInvInput f ℓ M_amb w'Gens uReds pts := by
      refine ⟨hIn.1, hIn.2.1, hw'Gens_eq ▸ hW'G'.trans hG'Gal, hw'Gens_eq ▸ hUW', hU_gal_mul, ?_, ?_, ?_⟩
      · intro g hg u hu; rw [hw'Gens_eq] at hg; exact hUNorm g (hW'G' hg) u hu
      · intro g hg x hx; rw [hw'Gens_eq] at hg; exact hG'pts g (hW'G' hg) x hx
      · intro g hg; rw [hw'Gens_eq] at hg; exact hfixKer ⟨hW'G' hg.1, hg.2⟩
    have hzSub_res := hrec w'Gens uReds pts (Or.inr ⟨rfl, h2q2_lt⟩) hW'_in hw'Gens_len hulen
    set zSub := (rec w'Gens uReds pts).run O
    obtain ⟨hzSubW, hzSubV, hzSubCB, hzSubG, hzSubD, hzSubStab⟩ := hzSub_res.1
    set uChain := (stabChainP n uReds).run O
    have hmem_U : ∀ g ∈ genGroup g'Reds, (memChainP uChain g).run O = true ↔ g ∈ genGroup uReds :=
      fun g _ => by
        rw [run_memChainP]
        have hch := stabChain_spec n uReds
        exact memChain_iff (by simpa [uChain, run_stabChainP] using hch) g
    set bfsG'U := (cosetSubgroupBFSP n g'Reds (fun g => memChainP uChain g) M_amb).run O
    let tsG'U := bfsG'U.2
    have hbfsG'U_spec := cosetSubgroupBFSP_spec O g'Reds (fun g => memChainP uChain g) M_amb
      (genGroup uReds) hUG' hmem_U hU_G'
    have htsG'U_tr : IsLeftTransversal (genGroup g'Reds) (genGroup uReds) tsG'U := hbfsG'U_spec.2.2.1
    have htsG'U_hd : tsG'U.head? = some 1 := hbfsG'U_spec.2.2.2.1
    have htsG'U_tail : tsG'U.tail.length ≤ M_amb :=
      (isLeftTransversal_tail_length_le hUG' htsG'U_tr).trans hU_G'
    have hc9_bfsU : (stabChainP n uReds).cost O +
        (cosetSubgroupBFSP n g'Reds (fun g => memChainP uChain g) M_amb).cost O ≤
        Kbfs * X₀ ^ (4 * Kbfs) := by
      have h0 := hKbfs n M_amb g'Reds uReds hUG' hU_G'
      have hbind : (stabChainP n uReds).cost O +
          (cosetSubgroupBFSP n g'Reds (fun g => memChainP uChain g) M_amb).cost O =
          (do let uChain ← stabChainP n uReds
              cosetSubgroupBFSP n g'Reds (fun g => memChainP uChain g) M_amb).cost O := by
        simp only [Prog.cost_bind]; rfl
      rw [hbind]
      refine h0.trans (Nat.mul_le_mul_left Kbfs ?_)
      have harg : M_amb + n + g'Reds.length + uReds.length + 2 ≤ X₀ ^ 4 := by
        have h4 := four_terms_sq_le_pow4 hX2 (hg'len.trans hsq_n) (hulen.trans hsq_n)
        have hMn2 : M_amb + n + 2 ≤ X₀ := by dsimp only [X₀]; omega
        omega
      exact (Nat.pow_le_pow_left harg Kbfs).trans (by rw [← pow_mul])
    have hq1_le_20 : 20 * tildeUB0.relIndex G'_B0 ≤ 400 * tildeUB0.relIndex G'_B0 :=
      Nat.mul_le_mul_right _ (by decide)
    have hzW'_sd := slp_size_deg_le_of_out (a := a) (r := r) (hq1_le_q.trans hU_G') hzW'_cb
      (hzW'_gd.1.trans (Nat.mul_le_mul_right (n + 2) (Nat.mul_le_mul_right (16 ^ r) hq1_le_20)))
      (hzW'_gd.2.trans (Nat.mul_le_mul_right (n + 2) (Nat.mul_le_mul_right (16 ^ r) hq1_le_20)))
    have hq2_M : (genGroup uReds).relIndex (genGroup w'Gens) ≤ M_amb := by
      rw [hrel_q2]
      exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (h2q2_q.trans hU_G')
    have hzSub_sd := slp_size_deg_le_of_out (a := a) (r := r) hq2_M hzSubCB hzSubG hzSubD
    have hc10_comb : (combineSLPsAddP f a M_amb zW' zSub tsG'U.tail).cost O ≤
        Kca * 2 ^ ((4 * Kca) * r) * X₀ ^ (18 * Kca) := by
      have harg : M_amb + zW'.size + zSub.size + zW'.deg + zSub.deg + tsG'U.tail.length + inSize f a + 2 ≤
          16 ^ r * (20000 * X₀ ^ 3) := by
        have h16 : 1 ≤ 16 ^ r := Nat.one_le_pow r 16 (by decide)
        have hX23 : X₀ ^ 2 ≤ X₀ ^ 3 := Nat.pow_le_pow_right hX1 (by decide)
        have hdgW : zW'.deg ≤ 16 ^ r * (400 * X₀ ^ 3) :=
          hzW'_sd.2.trans (Nat.mul_le_mul_left (16 ^ r) (Nat.mul_le_mul_left 400 hX23))
        have hdgS : zSub.deg ≤ 16 ^ r * (400 * X₀ ^ 3) :=
          hzSub_sd.2.trans (Nat.mul_le_mul_left (16 ^ r) (Nat.mul_le_mul_left 400 hX23))
        have hMX3 : M_amb ≤ X₀ ^ 3 := (by dsimp only [X₀]; omega : M_amb ≤ X₀).trans (le_self_pow₀ hX1 (by decide))
        have htl3 : tsG'U.tail.length ≤ X₀ ^ 3 := (htsG'U_tail.trans (by dsimp only [X₀]; omega)).trans (le_self_pow₀ hX1 (by decide))
        have hin3 : inSize f a + 2 ≤ X₀ ^ 3 := (by dsimp only [X₀]; omega : inSize f a + 2 ≤ X₀).trans (le_self_pow₀ hX1 (by decide))
        calc M_amb + zW'.size + zSub.size + zW'.deg + zSub.deg + tsG'U.tail.length + inSize f a + 2
            = M_amb + zW'.size + zSub.size + zW'.deg + zSub.deg + tsG'U.tail.length + (inSize f a + 2) := by omega
          _ ≤ 16 ^ r * (20000 * X₀ ^ 3) :=
              sub4b_comb_arg_le h16 hMX3 hzW'_sd.1 hzSub_sd.1 hdgW hdgS htl3 hin3
      exact (hKca f a M_amb zW' zSub tsG'U.tail hzW'_spec.1 hzSubW).trans
        ((Nat.mul_le_mul_left Kca (scale_16r_x3_pow_le hX2 harg)).trans_eq (mul_assoc _ _ _).symm)
    have hFixU : ∀ u ∈ genGroup uReds,
        slpVal ℓ (zW'.relabel u) = slpVal ℓ zW' ∧ slpVal ℓ (zSub.relabel u) = slpVal ℓ zSub :=
      fun u hu => ⟨(hzW'_spec.2.2.2.2.2 u (hW'G' (hUW' hu))).2 (hUW' hu),
        (hzSubStab u (by rw [hw'Gens_eq]; exact hUW' hu)).2 hu⟩
    have hMove : ∀ g ∈ genGroup g'Reds, g ∉ genGroup uReds →
        slpVal ℓ (zW'.relabel g) ≠ slpVal ℓ zW' ∨ slpVal ℓ (zSub.relabel g) ≠ slpVal ℓ zSub := by
      intro g hg hgu
      by_cases hgW' : g ∈ W'
      · exact Or.inr (mt (hzSubStab g (by rw [hw'Gens_eq]; exact hgW')).1 hgu)
      · exact Or.inl (mt (hzW'_spec.2.2.2.2.2 g hg).1 hgW')
    have hcomb := combineSLPsAddP_spec hO hg hG'Gal hUG' hU_gal htsG'U_tr htsG'U_hd
      hzW'_spec.1 hzSubW hzW'_spec.2.1 hzSubV hzW'_cb hzSubCB hFixU hMove
    have hzSubG' : zSub.gates.length + 3 ≤ 400 * (genGroup uReds).relIndex W' * 16 ^ r * (n + 2) := by
      rw [← hrel_q2]; exact hzSubG
    have hzSubD' : zSub.deg ≤ 400 * (genGroup uReds).relIndex W' * 16 ^ r * (n + 2) := by
      rw [← hrel_q2]; exact hzSubD
    have hgd_comb := sub4b_comb_gates_deg_le h2q1_q h2q2_q (relIndex_pos' (genGroup uReds) (genGroup g'Reds))
      hzW'_gd.1 hzSubG' hzW'_gd.2 hzSubD'
    have hbit_comb : bitLen ((1 + tsG'U.tail.length : ℕ) : ℤ) ≤ B_amb :=
      bitLen_constBound_of_add_one (Nat.add_le_add_left htsG'U_tail 1)
    have hres_out : NormalSubInvOut f ℓ M_amb g'Reds uReds pts
        ((subcase4bInvP f a M_amb rec pts b0 rest g'Reds uReds g'B0Gens uB0Gens orbU).run O) := by
      rw [hrun_eq, hbW]
      simp only [Bool.false_eq_true, ↓reduceIte, Prog.run_bind]
      refine ⟨hcomb.1, hcomb.2.1,
        SLP.constBitsLe_mono (max_le le_rfl (max_le le_rfl hbit_comb)) hcomb.2.2.1,
        ?_, ?_, hcomb.2.2.2.2.2⟩
      · rw [hcomb.2.2.2.1]; exact hgd_comb.1
      · exact hcomb.2.2.2.2.1.trans hgd_comb.2
    refine ⟨hres_out, ?_⟩
    rw [hcost_eq, hbW]
    simp only [Bool.false_eq_true, ↓reduceIte, Prog.cost_bind]
    have hc1_rec : (rec g'B0Gens tildeUB0Gens b0).cost O ≤
        C_rec * tildeUB0.relIndex G'_B0 * 2 ^ (E * r₀) * X₀ ^ F := by
      rw [← hrel_q1]; exact hw1_res.2
    have hc2_rec : (rec w'Gens uReds pts).cost O ≤
        C_rec * (genGroup uReds).relIndex W' * 2 ^ (E * r) * X₀ ^ F := by
      rw [← hrel_q2]; exact hzSub_res.2
    have hloc := sub4b_local_sum_le hX1 hr0_r (le_rfl : _ ≤ C_4b)
      hE1_4b hE2_4b hE3_4b hE4_4b
      hF1_4b hF2_4b hF3_4b hF4_4b hF5_4b hF6_4b hF7_4b hF8_4b hF9_4b
      hc1_pst hc2_sims hc3_sepB hc4_bfsB0' hc5_mu hc6_bfsW' hc7_sym hc8_sub hc9_bfsU hc10_comb
    have hrec_bnd := sub4b_rec_combine_cost hE hr0_add2 h2q1_q h2q2_q hc1_rec hc2_rec
    have htot_le : (pointStabChainP n g'B0Gens b0).cost O +
        ((simsReduceP (uB0Gens ++ jGens)).cost O +
        ((rec g'B0Gens tildeUB0Gens b0).cost O +
        ((sepBlockProdsP f a (B.length * B.length * M_amb + B.length) B).cost O +
        ((stabChainP n tildeUB0Gens).cost O +
        ((cosetSubgroupBFSP n g'B0Gens (fun g => memChainP tildeUChain g) M_amb).cost O +
        ((findSepIntP 1 pairList.length testSep).cost O +
        ((cosetSubgroupBFSP n g'Reds (fun g => subcase4bMemW'P f a M_amb B orbU w'₁ g) M_amb).cost O +
        ((symmetrizeSLPP f a M_amb w'₁ (orbU.map Prod.snd) tsG'W').cost O +
        ((isSubgroupGenP n w'Gens uReds).cost O +
        ((rec w'Gens uReds pts).cost O +
        ((stabChainP n uReds).cost O +
        ((cosetSubgroupBFSP n g'Reds (fun g => memChainP uChain g) M_amb).cost O +
         (combineSLPsAddP f a M_amb zW' zSub tsG'U.tail).cost O)))))))))))) ≤
        C_4b * 2 ^ (E_4b * r) * X₀ ^ F_4b +
        ((rec g'B0Gens tildeUB0Gens b0).cost O + (rec w'Gens uReds pts).cost O) :=
      sub4b_sum12_le hloc
    calc 8 * _ ≤ 8 * (C_4b * 2 ^ (E_4b * r) * X₀ ^ F_4b) +
          8 * ((rec g'B0Gens tildeUB0Gens b0).cost O + (rec w'Gens uReds pts).cost O) := by
          exact Nat.mul_le_mul_left 8 htot_le |>.trans_eq (Nat.mul_add 8 _ _)
      _ ≤ 8 * (C_4b * 2 ^ (E_4b * r) * X₀ ^ F_4b) +
          5 * (C_rec * (genGroup uReds).relIndex (genGroup g'Reds) * 2 ^ (E * pts.length) * X₀ ^ F) :=
        Nat.add_le_add_left hrec_bnd _

end Subcase4bSpec

end GaloisGroups.E2E.Primitive
