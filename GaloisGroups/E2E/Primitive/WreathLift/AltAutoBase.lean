import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsAlt
import GaloisGroups.E2E.Primitive.WreathLift.SubgroupInvLeafBase

/-!
# Elementary `3`-Cycle Calculus and Order-3 Centralizer Bounds (`AltAutoBase`)

Provides:
1. `cyc3` (`a ↦ b ↦ c ↦ a`): elementary permutation identities, conjugacy (`cyc3_conj_alt`),
   and full generation `genGroup_cyc3_zero_one_eq_alt`.
2. `centralizer_cyc3_lower_bound`: `3 * (m - 3)! ≤ 2 * |C_{A_m}(cyc3 0 1 2)|` (`5 ≤ m`).
3. `centralizer_order3_upper_bound`: for any `g : Perm (Fin m)` with `g^3 = 1, g ≠ 1`,
   `|C_{S_m}(g)| ≤ 3^k * k! * (m - 3*k)!` (`k = 1` iff `g` is a `3`-cycle).
4. `nat_pow3_fact_lt`: `2 * (3^k * k! * (m - 3*k)!) < 3 * (m - 3)!` (`7 ≤ m, 2 ≤ k`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset
open GaloisGroups.E2E.Primitive.SimpleQuotients

/-! ## 1. Elementary `3`-cycle identities (`cyc3`) -/

section Cyc3

/-- Canonical 3-cycle `a ↦ b ↦ c ↦ a` (on distinct `a, b, c : Fin m`). -/
def cyc3 {m : ℕ} (a b c : Fin m) : Perm (Fin m) :=
  Equiv.swap a c * Equiv.swap a b

lemma cyc3_fst {m : ℕ} {a b c : Fin m} (hab : a ≠ b) (_hac : a ≠ c) (hbc : b ≠ c) :
    cyc3 a b c a = b := by
  rw [cyc3, Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab.symm hbc]

lemma cyc3_snd {m : ℕ} {a b c : Fin m} (_hab : a ≠ b) (_hac : a ≠ c) (_hbc : b ≠ c) :
    cyc3 a b c b = c := by
  rw [cyc3, Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]

lemma cyc3_thd {m : ℕ} {a b c : Fin m} (_hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cyc3 a b c c = a := by
  rw [cyc3, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_right]

lemma cyc3_other {m : ℕ} {a b c x : Fin m}
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) : cyc3 a b c x = x := by
  rw [cyc3, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hxa hxc]

lemma cyc3_mem_alt {m : ℕ} {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) :
    cyc3 a b c ∈ alternatingGroup (Fin m) := by
  dsimp only [cyc3]
  rw [Equiv.Perm.mem_alternatingGroup, Perm.sign_mul, Perm.sign_swap hac, Perm.sign_swap hab]
  decide

lemma cyc3_inv {m : ℕ} (a b c : Fin m) : (cyc3 a b c)⁻¹ = cyc3 a c b := by
  dsimp [cyc3]; simp [mul_inv_rev, Equiv.swap_inv]

lemma cyc3_pow_three {m : ℕ} {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cyc3 a b c ^ 3 = 1 := by
  ext x
  by_cases hxa : x = a
  · subst hxa
    simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply, Perm.one_apply]
    rw [cyc3_fst hab hac hbc, cyc3_snd hab hac hbc, cyc3_thd hab hac hbc]
  · by_cases hxb : x = b
    · subst hxb
      simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply, Perm.one_apply]
      rw [cyc3_snd hab hac hbc, cyc3_thd hab hac hbc, cyc3_fst hab hac hbc]
    · by_cases hxc : x = c
      · subst hxc
        simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply, Perm.one_apply]
        rw [cyc3_thd hab hac hbc, cyc3_fst hab hac hbc, cyc3_snd hab hac hbc]
      · simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply, Perm.one_apply,
          cyc3_other hxa hxb hxc]

lemma cyc3_orderOf {m : ℕ} {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    orderOf (cyc3 a b c) = 3 := by
  apply orderOf_eq_prime (cyc3_pow_three hab hac hbc)
  intro h1
  have := congrArg (fun p : Perm (Fin m) => p a) h1
  rw [cyc3_fst hab hac hbc, Perm.one_apply] at this
  exact hab this.symm

lemma conj_swap_perm {m : ℕ} (g : Perm (Fin m)) (a b : Fin m) :
    g * Equiv.swap a b * g⁻¹ = Equiv.swap (g a) (g b) := by
  ext x
  have ha : (g⁻¹ x = a) ↔ (x = g a) := by
    constructor <;> intro h
    · rw [← h, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
    · rw [h, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
  have hb : (g⁻¹ x = b) ↔ (x = g b) := by
    constructor <;> intro h
    · rw [← h, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
    · rw [h, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
  simp only [Perm.mul_apply, Equiv.swap_apply_def, ha, hb]
  split_ifs <;> simp

lemma cyc3_conj {m : ℕ} (g : Perm (Fin m)) (a b c : Fin m) :
    g * cyc3 a b c * g⁻¹ = cyc3 (g a) (g b) (g c) := by
  dsimp only [cyc3]
  calc g * (Equiv.swap a c * Equiv.swap a b) * g⁻¹
      = (g * Equiv.swap a c * g⁻¹) * (g * Equiv.swap a b * g⁻¹) := by group
    _ = Equiv.swap (g a) (g c) * Equiv.swap (g a) (g b) := by
        rw [conj_swap_perm, conj_swap_perm]

lemma cyc3_rot {m : ℕ} {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cyc3 b c a = cyc3 a b c := by
  ext x
  by_cases hxa : x = a
  · subst hxa; rw [cyc3_thd hbc hab.symm hac.symm, cyc3_fst hab hac hbc]
  · by_cases hxb : x = b
    · subst hxb; rw [cyc3_fst hbc hab.symm hac.symm, cyc3_snd hab hac hbc]
    · by_cases hxc : x = c
      · subst hxc; rw [cyc3_snd hbc hab.symm hac.symm, cyc3_thd hab hac hbc]
      · rw [cyc3_other hxb hxc hxa, cyc3_other hxa hxb hxc]

lemma cyc3_zero_trans {m : ℕ} (z a b c : Fin m) :
    cyc3 z b a * cyc3 z c b = cyc3 z c a := by
  dsimp only [cyc3]
  calc (Equiv.swap z a * Equiv.swap z b) * (Equiv.swap z b * Equiv.swap z c)
      = Equiv.swap z a * ((Equiv.swap z b * Equiv.swap z b) * Equiv.swap z c) := by group
    _ = Equiv.swap z a * Equiv.swap z c := by rw [Equiv.swap_mul_self, one_mul]

lemma cyc3_from_zero {m : ℕ} {z a b c : Fin m}
    (haz : a ≠ z) (hbz : b ≠ z) (hcz : c ≠ z)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cyc3 a b c = cyc3 z c a * cyc3 z a b := by
  ext x
  rw [Perm.mul_apply]
  by_cases hxa : x = a
  · subst hxa
    rw [cyc3_fst hab hac hbc, cyc3_snd haz.symm hbz.symm hab,
      cyc3_other hbz hbc hab.symm]
  · by_cases hxb : x = b
    · subst hxb
      rw [cyc3_snd hab hac hbc, cyc3_thd haz.symm hbz.symm hab,
        cyc3_fst hcz.symm haz.symm hac.symm]
    · by_cases hxc : x = c
      · subst hxc
        rw [cyc3_thd hab hac hbc, cyc3_other hcz hac.symm hbc.symm,
          cyc3_snd hcz.symm haz.symm hac.symm]
      · by_cases hxz : x = z
        · subst hxz
          rw [cyc3_other haz.symm hbz.symm hcz.symm, cyc3_fst haz.symm hbz.symm hab,
            cyc3_thd hcz.symm haz.symm hac.symm]
        · rw [cyc3_other hxa hxb hxc, cyc3_other hxz hxa hxb, cyc3_other hxz hxc hxa]

lemma exists_perm_triple {m : ℕ} (a b c a' b' c' : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c') :
    ∃ σ : Perm (Fin m), σ a = a' ∧ σ b = b' ∧ σ c = c' := by
  let s1 := Equiv.swap a a'
  let b1 := s1 b
  let c1 := s1 c
  have hs1a : s1 a = a' := Equiv.swap_apply_left a a'
  have hb1 : b1 ≠ a' := fun h => hab (s1.injective (h.trans hs1a.symm)).symm
  have hc1 : c1 ≠ a' := fun h => hac (s1.injective (h.trans hs1a.symm)).symm
  have hbc1 : b1 ≠ c1 := fun h => hbc (s1.injective h)
  let s2 := Equiv.swap b1 b'
  let c2 := s2 c1
  have hs2a : s2 a' = a' := Equiv.swap_apply_of_ne_of_ne hb1.symm hab'
  have hs2b : s2 b1 = b' := Equiv.swap_apply_left b1 b'
  have hc2a : c2 ≠ a' := fun h => hc1 (s2.injective (h.trans hs2a.symm))
  have hc2b : c2 ≠ b' := fun h => hbc1 (s2.injective (h.trans hs2b.symm)).symm
  let s3 := Equiv.swap c2 c'
  refine ⟨s3 * s2 * s1, ?_, ?_, ?_⟩
  · simp only [Perm.mul_apply, hs1a, hs2a]
    exact Equiv.swap_apply_of_ne_of_ne hc2a.symm hac'
  · simp only [Perm.mul_apply]; change s3 (s2 b1) = b'; rw [hs2b]
    exact Equiv.swap_apply_of_ne_of_ne hc2b.symm hbc'
  · simp only [Perm.mul_apply]; exact Equiv.swap_apply_left c2 c'

lemma cyc3_conj_alt {m : ℕ} (hm : 5 ≤ m) {a b c a' b' c' : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c') :
    ∃ g ∈ alternatingGroup (Fin m), g * cyc3 a b c * g⁻¹ = cyc3 a' b' c' := by
  obtain ⟨σ, hσa, hσb, hσc⟩ := exists_perm_triple a b c a' b' c' hab hac hbc hab' hac' hbc'
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hpos | hneg
  · exact ⟨σ, Equiv.Perm.mem_alternatingGroup.2 hpos, by rw [cyc3_conj, hσa, hσb, hσc]⟩
  · let R := (Finset.univ : Finset (Fin m)) \ {a', b', c'}
    have hR : 2 ≤ R.card := by
      have hs : ({a', b', c'} : Finset (Fin m)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
      have hd := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin m)) {a', b', c'}
      have hi : (Finset.univ ∩ ({a', b', c'} : Finset (Fin m))).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_right).trans hs
      rw [Finset.card_univ, Fintype.card_fin] at hd
      change R.card + _ = m at hd
      omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 (by omega : 1 < R.card)
    have hua : u ≠ a' ∧ u ≠ b' ∧ u ≠ c' := by
      simpa [R, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] using hu
    have hva : v ≠ a' ∧ v ≠ b' ∧ v ≠ c' := by
      simpa [R, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] using hv
    let τ := Equiv.swap u v * σ
    have hτ_alt : τ ∈ alternatingGroup (Fin m) := by
      rw [Equiv.Perm.mem_alternatingGroup, Perm.sign_mul, Perm.sign_swap huv, hneg]; decide
    refine ⟨τ, hτ_alt, ?_⟩
    rw [cyc3_conj]
    have h1 : τ a = a' := by simp [τ, hσa, Equiv.swap_apply_of_ne_of_ne hua.1.symm hva.1.symm]
    have h2 : τ b = b' := by simp [τ, hσb, Equiv.swap_apply_of_ne_of_ne hua.2.1.symm hva.2.1.symm]
    have h3 : τ c = c' := by simp [τ, hσc, Equiv.swap_apply_of_ne_of_ne hua.2.2.symm hva.2.2.symm]
    rw [h1, h2, h3]

lemma card_alt_eq_half_fact {m : ℕ} (hm : 2 ≤ m) :
    2 * Nat.card (alternatingGroup (Fin m)) = m.factorial :=
  SimpleQuotients.two_mul_card_alternatingGroup_fin hm

lemma genGroup_cyc3_zero_one_eq_alt {m : ℕ} (hm : 3 ≤ m)
    {H : Subgroup (Perm (Fin m))}
    (hgen : ∀ x : Fin m, x ≠ ⟨0, by omega⟩ → x ≠ ⟨1, by omega⟩ →
      cyc3 ⟨0, by omega⟩ ⟨1, by omega⟩ x ∈ H) :
    alternatingGroup (Fin m) ≤ H := by
  let z0 : Fin m := ⟨0, by omega⟩
  let z1 : Fin m := ⟨1, by omega⟩
  have h0ab : ∀ a b : Fin m, a ≠ z0 → b ≠ z0 → a ≠ b → cyc3 z0 a b ∈ H := by
    intro a b ha hb hab
    by_cases ha1 : a = z1
    · subst ha1; exact hgen b hb hab.symm
    · by_cases hb1 : b = z1
      · subst hb1
        have h1 : cyc3 z0 z1 a ∈ H := hgen a ha ha1
        simpa [cyc3_inv] using H.inv_mem h1
      · have h1 := hgen a ha ha1
        have h2 := hgen b hb hb1
        have hinv : cyc3 z0 a z1 ∈ H := by simpa [cyc3_inv] using H.inv_mem h1
        rw [← cyc3_zero_trans z0 b z1 a]
        exact H.mul_mem h2 hinv
  have hall3 : ∀ a b c : Fin m, a ≠ b → a ≠ c → b ≠ c → cyc3 a b c ∈ H := by
    intro a b c hab hac hbc
    by_cases ha : a = z0
    · subst ha; exact h0ab b c hab.symm hac.symm hbc
    · by_cases hb : b = z0
      · subst hb; rw [← cyc3_rot hab hac hbc]; exact h0ab c a hbc.symm hab hac.symm
      · by_cases hc : c = z0
        · subst hc; rw [← cyc3_rot hab ha hb, ← cyc3_rot hb hab.symm (Ne.symm ha)]; exact h0ab a b ha hb hab
        · rw [cyc3_from_zero ha hb hc hab hac hbc]
          exact H.mul_mem (h0ab c a hc ha hac.symm) (h0ab a b ha hb hab)
  intro σ hσ
  have hswap2 : ∀ s₁ s₂ : Perm (Fin m), Equiv.Perm.IsSwap s₁ → Equiv.Perm.IsSwap s₂ → s₁ * s₂ ∈ H := by
    rintro s₁ s₂ ⟨w, x, hwx, rfl⟩ ⟨y, z, hyz, rfl⟩
    rcases eq_or_ne w y with rfl | hwy
    · rcases eq_or_ne x z with rfl | hxz
      · rw [Equiv.swap_mul_self]; exact H.one_mem
      · simpa [cyc3] using hall3 w z x hyz hwx hxz.symm
    · rcases eq_or_ne w z with rfl | hwz
      · rcases eq_or_ne x y with rfl | hxy
        · rw [Equiv.swap_comm x w, Equiv.swap_mul_self]; exact H.one_mem
        · rw [Equiv.swap_comm y w]
          simpa [cyc3] using hall3 w y x hyz.symm hwx hxy.symm
      · rcases eq_or_ne x y with rfl | hxy
        · rw [Equiv.swap_comm w x]
          simpa [cyc3] using hall3 x z w hyz hwx.symm hwz.symm
        · rcases eq_or_ne x z with rfl | hxz
          · rw [Equiv.swap_comm w x, Equiv.swap_comm y x]
            simpa [cyc3] using hall3 x y w hyz.symm hwx.symm hwy.symm
          · have heq : Equiv.swap w x * Equiv.swap y z = cyc3 w y x * cyc3 y z w := by
              dsimp only [cyc3]
              calc Equiv.swap w x * Equiv.swap y z
                  = Equiv.swap w x * ((Equiv.swap w y * Equiv.swap w y) * Equiv.swap y z) := by
                      rw [Equiv.swap_mul_self, one_mul]
                _ = (Equiv.swap w x * Equiv.swap w y) * (Equiv.swap y w * Equiv.swap y z) := by
                      rw [Equiv.swap_comm y w]; group
            rw [heq]
            exact H.mul_mem (hall3 w y x hwy hwx hxy.symm) (hall3 y z w hyz hwy.symm hwz.symm)
  have hlist : ∀ (n : ℕ) (l : List (Perm (Fin m))),
      (∀ g ∈ l, Equiv.Perm.IsSwap g) → l.length = 2 * n → l.prod ∈ H := by
    intro n
    induction n with
    | zero =>
      intro l _ hn
      have hl0 : l = [] := List.eq_nil_of_length_eq_zero hn
      subst hl0; simp [H.one_mem]
    | succ k ih =>
      intro l hl hn
      rcases l with _ | ⟨s₁, _ | ⟨s₂, rest⟩⟩
      · simp at hn
      · rw [List.length_singleton] at hn; omega
      · rw [List.prod_cons, List.prod_cons, ← mul_assoc]
        have hrest : rest.length = 2 * k := by simp only [List.length_cons] at hn; omega
        refine H.mul_mem (hswap2 s₁ s₂ (hl s₁ List.mem_cons_self)
            (hl s₂ (List.mem_cons_of_mem _ List.mem_cons_self))) ?_
        exact ih rest (fun s hs => hl s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))) hrest
  obtain ⟨⟨l, rfl, hl⟩, _⟩ := Trunc.exists_rep (Equiv.Perm.truncSwapFactors σ)
  obtain ⟨n, hn⟩ := (Equiv.Perm.prod_list_swap_mem_alternatingGroup_iff_even_length hl).1 hσ
  rw [← two_mul] at hn
  exact hlist n l hl hn

end Cyc3

/-! ## 2. Centralizer bounds for order-3 elements (`m ≥ 7`) -/

section Order3Centralizer

private def liftTailPerm {m : ℕ} (hm : 3 ≤ m) (p : Perm (Fin (m - 3))) : Perm (Fin m) where
  toFun x := if h : 3 ≤ x.1 then ⟨(p ⟨x.1 - 3, by omega⟩).1 + 3, by omega⟩ else x
  invFun x := if h : 3 ≤ x.1 then ⟨(p⁻¹ ⟨x.1 - 3, by omega⟩).1 + 3, by omega⟩ else x
  left_inv x := by
    by_cases h : 3 ≤ x.1
    · have h3 : 3 ≤ (p ⟨x.1 - 3, by omega⟩).1 + 3 := by omega
      simp only [h, h3, ↓reduceDIte]
      apply Fin.ext; dsimp only
      simp only [Nat.add_sub_cancel, Fin.eta, Perm.inv_def, Equiv.symm_apply_apply]
      exact Nat.sub_add_cancel h
    · simp [h]
  right_inv x := by
    by_cases h : 3 ≤ x.1
    · have h3 : 3 ≤ (p⁻¹ ⟨x.1 - 3, by omega⟩).1 + 3 := by omega
      simp only [h, h3, ↓reduceDIte]
      apply Fin.ext; dsimp only
      simp only [Nat.add_sub_cancel, Fin.eta, Perm.inv_def, Equiv.apply_symm_apply]
      exact Nat.sub_add_cancel h
    · simp [h]

private lemma liftTailPerm_one {m : ℕ} (hm : 3 ≤ m) : liftTailPerm hm 1 = 1 := by
  apply Equiv.Perm.ext; intro x
  by_cases h : 3 ≤ x.1
  · apply Fin.ext; simp [liftTailPerm, h]
  · simp [liftTailPerm, h]

private lemma liftTailPerm_mul {m : ℕ} (hm : 3 ≤ m) (p q : Perm (Fin (m - 3))) :
    liftTailPerm hm (p * q) = liftTailPerm hm p * liftTailPerm hm q := by
  ext x
  by_cases h : 3 ≤ x.1
  · have h3 : 3 ≤ (q ⟨x.1 - 3, by omega⟩).1 + 3 := by omega
    simp [liftTailPerm, h, h3, Perm.mul_apply]
  · simp [liftTailPerm, h]

private lemma liftTailPerm_swap {m : ℕ} (hm : 3 ≤ m) {i j : Fin (m - 3)} (_hij : i ≠ j) :
    liftTailPerm hm (Equiv.swap i j) = Equiv.swap ⟨i.1 + 3, by omega⟩ ⟨j.1 + 3, by omega⟩ := by
  apply Equiv.Perm.ext; intro x
  dsimp only [liftTailPerm, Equiv.coe_fn_mk]
  split_ifs with h3
  · apply Fin.ext; dsimp only
    by_cases hxi : x = ⟨i.1 + 3, by omega⟩
    · have harg : (⟨x.1 - 3, by omega⟩ : Fin (m - 3)) = i := Fin.ext (by simp [hxi])
      rw [harg, Equiv.swap_apply_left, hxi, Equiv.swap_apply_left]
    · by_cases hxj : x = ⟨j.1 + 3, by omega⟩
      · have harg : (⟨x.1 - 3, by omega⟩ : Fin (m - 3)) = j := Fin.ext (by simp [hxj])
        rw [harg, Equiv.swap_apply_right, hxj, Equiv.swap_apply_right]
      · have hni : (⟨x.1 - 3, by omega⟩ : Fin (m - 3)) ≠ i := fun h =>
          hxi (Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega))
        have hnj : (⟨x.1 - 3, by omega⟩ : Fin (m - 3)) ≠ j := fun h =>
          hxj (Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega))
        rw [Equiv.swap_apply_of_ne_of_ne hni hnj, Equiv.swap_apply_of_ne_of_ne hxi hxj]
        exact Nat.sub_add_cancel h3
  · have hxi : x ≠ ⟨i.1 + 3, by omega⟩ := fun h => by
      have hv := congrArg Fin.val h; dsimp only at hv; omega
    have hxj : x ≠ ⟨j.1 + 3, by omega⟩ := fun h => by
      have hv := congrArg Fin.val h; dsimp only at hv; omega
    exact (Equiv.swap_apply_of_ne_of_ne hxi hxj).symm

private lemma liftTailPerm_mem_alt {m : ℕ} (hm : 3 ≤ m) {p : Perm (Fin (m - 3))}
    (hp : p ∈ alternatingGroup (Fin (m - 3))) :
    liftTailPerm hm p ∈ alternatingGroup (Fin m) := by
  have hlist : ∀ (n : ℕ) (l : List (Perm (Fin (m - 3)))),
      (∀ g ∈ l, Equiv.Perm.IsSwap g) → l.length = 2 * n →
      liftTailPerm hm l.prod ∈ alternatingGroup (Fin m) := by
    intro n
    induction n with
    | zero =>
      intro l _ hn
      have : l = [] := List.eq_nil_of_length_eq_zero hn
      subst this; simp [liftTailPerm_one, (alternatingGroup (Fin m)).one_mem]
    | succ k ih =>
      intro l hl hn
      rcases l with _ | ⟨s₁, _ | ⟨s₂, rest⟩⟩
      · simp at hn
      · rw [List.length_singleton] at hn; omega
      · rw [List.prod_cons, List.prod_cons, ← mul_assoc, liftTailPerm_mul]
        have hrest : rest.length = 2 * k := by simp only [List.length_cons] at hn; omega
        obtain ⟨i₁, j₁, h1, rfl⟩ := hl s₁ List.mem_cons_self
        obtain ⟨i₂, j₂, h2, rfl⟩ := hl s₂ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hm1 : liftTailPerm hm (Equiv.swap i₁ j₁ * Equiv.swap i₂ j₂) ∈ alternatingGroup (Fin m) := by
          rw [liftTailPerm_mul, liftTailPerm_swap hm h1, liftTailPerm_swap hm h2,
            Equiv.Perm.mem_alternatingGroup, Perm.sign_mul,
            Perm.sign_swap (by intro h; apply h1; ext; injection h with h'; omega),
            Perm.sign_swap (by intro h; apply h2; ext; injection h with h'; omega)]
          decide
        exact (alternatingGroup (Fin m)).mul_mem hm1
          (ih rest (fun s hs => hl s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))) hrest)
  obtain ⟨⟨l, rfl, hl⟩, _⟩ := Trunc.exists_rep (Equiv.Perm.truncSwapFactors p)
  obtain ⟨n, hn⟩ := (Equiv.Perm.prod_list_swap_mem_alternatingGroup_iff_even_length hl).1 hp
  rw [← two_mul] at hn
  exact hlist n l hl hn

private lemma liftTailPerm_injective {m : ℕ} (hm : 3 ≤ m) :
    Function.Injective (liftTailPerm hm) := by
  intro p q hpq
  ext i
  have h0 := congrArg (fun r : Perm (Fin m) => (r ⟨i.1 + 3, by omega⟩).1) hpq
  simpa [liftTailPerm, show 3 ≤ i.1 + 3 by omega] using h0

lemma centralizer_cyc3_lower_bound {m : ℕ} (hm : 5 ≤ m) :
    let c : alternatingGroup (Fin m) := ⟨cyc3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩,
      cyc3_mem_alt (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])⟩
    3 * (m - 3).factorial ≤ 2 * Nat.card (Subgroup.centralizer ({c} : Set (alternatingGroup (Fin m)))) := by
  intro c
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have h02 : (⟨0, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have h12 : (⟨1, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have hcomm : ∀ p : Perm (Fin (m - 3)),
      liftTailPerm (by omega : 3 ≤ m) p * c.1 = c.1 * liftTailPerm (by omega : 3 ≤ m) p := by
    intro p
    apply Equiv.Perm.ext; intro x
    by_cases h : 3 ≤ x.1
    · have hpx : 3 ≤ (liftTailPerm (by omega : 3 ≤ m) p x).1 := by
        simp [liftTailPerm, h]
      simp only [Perm.mul_apply, c]
      rw [cyc3_other (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff]; omega),
        cyc3_other (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff]; omega)]
    · have hcx : ¬ 3 ≤ (c.1 x).1 := by
        rcases x with ⟨v, hv⟩
        dsimp only at h
        have hv012 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
        rcases hv012 with rfl | rfl | rfl
        · change ¬ 3 ≤ (cyc3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩).1
          rw [cyc3_fst h01 h02 h12]; change ¬ 3 ≤ 1; omega
        · change ¬ 3 ≤ (cyc3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩).1
          rw [cyc3_snd h01 h02 h12]; change ¬ 3 ≤ 2; omega
        · change ¬ 3 ≤ (cyc3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩).1
          rw [cyc3_thd h01 h02 h12]; change ¬ 3 ≤ 0; omega
      dsimp only [Perm.mul_apply, liftTailPerm, Equiv.coe_fn_mk]
      split_ifs
      rfl
  have hm3 : 3 ≤ m := by omega
  let φ : alternatingGroup (Fin (m - 3)) × Fin 3 →
      Subgroup.centralizer ({c} : Set (alternatingGroup (Fin m))) :=
    fun ⟨p, j⟩ =>
      ⟨⟨liftTailPerm hm3 p.1, liftTailPerm_mem_alt hm3 p.2⟩ * c ^ j.1, by
        rw [Subgroup.mem_centralizer_iff]
        intro y hy
        simp only [Set.mem_singleton_iff] at hy
        subst hy
        have hlt_comm : (⟨liftTailPerm hm3 p.1, liftTailPerm_mem_alt hm3 p.2⟩ :
            alternatingGroup (Fin m)) * c =
            c * ⟨liftTailPerm hm3 p.1, liftTailPerm_mem_alt hm3 p.2⟩ :=
          Subtype.ext (hcomm p.1)
        have hpow_comm : c * c ^ j.1 = c ^ j.1 * c := (pow_succ' c j.1).symm.trans (pow_succ c j.1)
        calc (c * (⟨liftTailPerm hm3 p.1, _⟩ * c ^ j.1) : alternatingGroup (Fin m))
            = (c * ⟨liftTailPerm hm3 p.1, _⟩) * c ^ j.1 := by rw [mul_assoc]
          _ = (⟨liftTailPerm hm3 p.1, _⟩ * c) * c ^ j.1 := by rw [hlt_comm]
          _ = ⟨liftTailPerm hm3 p.1, _⟩ * (c ^ j.1 * c) := by rw [mul_assoc, hpow_comm]
          _ = (⟨liftTailPerm hm3 p.1, _⟩ * c ^ j.1) * c := by rw [mul_assoc]⟩
  have hinj : Function.Injective φ := by
    rintro ⟨p₁, j₁⟩ ⟨p₂, j₂⟩ heq
    have hval := congrArg (fun z : Subgroup.centralizer ({c} : Set (alternatingGroup (Fin m))) => z.1.1) heq
    have hc_pow : ∀ j : Fin 3, (c.1 ^ j.1) ⟨0, by omega⟩ = ⟨j.1, by omega⟩ := by
      intro j
      fin_cases j
      · rfl
      · change cyc3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩ = ⟨1, by omega⟩
        exact cyc3_fst h01 h02 h12
      · change (c.1 * (c.1 * 1)) ⟨0, by omega⟩ = ⟨2, by omega⟩
        simp only [mul_one, Perm.mul_apply]
        change cyc3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (cyc3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩) = ⟨2, by omega⟩
        rw [cyc3_fst h01 h02 h12, cyc3_snd h01 h02 h12]
    have hj_eq : j₁ = j₂ := by
      have h0 := congrArg (fun σ : Perm (Fin m) => σ ⟨0, by omega⟩) hval
      simp only [φ, Subgroup.coe_mul, Subgroup.coe_pow, Perm.mul_apply] at h0
      have hpow0 : ∀ (p : alternatingGroup (Fin (m - 3))) (j : Fin 3),
          liftTailPerm (by omega : 3 ≤ m) p.1 ((c.1 ^ j.1) ⟨0, by omega⟩) = ⟨j.1, by omega⟩ := by
        intro p j
        rw [hc_pow j]
        have hlt3 : ¬ 3 ≤ j.1 := by omega
        simp [liftTailPerm, hlt3]
      have h1' : (⟨j₁.1, by omega⟩ : Fin m) = ⟨j₂.1, by omega⟩ :=
        (hpow0 p₁ j₁).symm.trans (h0.trans (hpow0 p₂ j₂))
      exact Fin.ext (by injection h1')
    subst hj_eq
    have hp_val : liftTailPerm (by omega : 3 ≤ m) p₁.1 = liftTailPerm (by omega : 3 ≤ m) p₂.1 := by
      have h' : liftTailPerm (by omega : 3 ≤ m) p₁.1 * c.1 ^ j₁.1 =
          liftTailPerm (by omega : 3 ≤ m) p₂.1 * c.1 ^ j₁.1 := by
        simpa [φ, Subgroup.coe_mul, Subgroup.coe_pow] using hval
      exact mul_right_cancel h'
    have hp_eq : p₁ = p₂ := Subtype.ext (liftTailPerm_injective _ hp_val)
    rw [hp_eq]
  have hcard_le := Nat.card_le_card_of_injective φ hinj
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin] at hcard_le
  have hcf := card_alt_eq_half_fact (m := m - 3) (by omega)
  omega

private lemma order3_orbit_rep {m : ℕ} {g : Perm (Fin m)} (hg3 : g ^ 3 = 1) (x : Fin m)
    (hx : g x ≠ x) :
    let cyc := fun y : Fin m => min y (min (g y) ((g * g) y))
    g (cyc x) ≠ cyc x ∧ cyc (g x) = cyc x ∧
    cyc x ≠ g (cyc x) ∧ cyc x ≠ (g * g) (cyc x) ∧ g (cyc x) ≠ (g * g) (cyc x) := by
  have hg3' : g * (g * g) = 1 := by simpa [pow_succ, pow_zero, one_mul, mul_assoc] using hg3
  have hg_inj : ∀ y : Fin m, g y ≠ y → g (g y) ≠ y := by
    intro y hy h2
    have h3 : g (g (g y)) = y := by
      calc g (g (g y)) = (g * (g * g)) y := rfl
        _ = y := by rw [hg3', Perm.one_apply]
    rw [h2] at h3
    exact hy h3
  have hg_inv_step : ∀ y : Fin m, (g * g) (g y) = y := fun y => by
    calc (g * g) (g y) = (g * (g * g)) y := rfl
      _ = y := by rw [hg3', Perm.one_apply]
  have cyc_eq : ∀ y : Fin m, min (g y) (min ((g * g) y) ((g * g) (g y))) =
      min y (min (g y) ((g * g) y)) := fun y => by
    rw [hg_inv_step y]; ac_rfl
  have hcyc_gx : min (g x) (min (g (g x)) ((g * g) (g x))) = min x (min (g x) ((g * g) x)) :=
    cyc_eq x
  have hne : g (min x (min (g x) ((g * g) x))) ≠ min x (min (g x) ((g * g) x)) := by
    rcases le_total x (min (g x) ((g * g) x)) with h1 | h1
    · rw [min_eq_left h1]; exact hx
    · rw [min_eq_right h1]
      rcases le_total (g x) ((g * g) x) with h2 | h2
      · rw [min_eq_left h2]; exact fun h => hx (g.injective h)
      · rw [min_eq_right h2]
        intro hfeq
        have h3 : g ((g * g) x) = x := by rw [← Perm.mul_apply, hg3', Perm.one_apply]
        rw [h3] at hfeq
        exact hg_inj x hx hfeq.symm
  refine ⟨hne, hcyc_gx, hne.symm, (hg_inj _ hne).symm, ?_⟩
  intro h23
  exact hne (g.injective h23).symm

private noncomputable def o3F {m : ℕ} (g : Perm (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter (fun x => g x = x)

private noncomputable def o3Cyc {m : ℕ} (g : Perm (Fin m)) (y : Fin m) : Fin m :=
  min y (min (g y) ((g * g) y))

private noncomputable def o3RepsFin {m : ℕ} (g : Perm (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter (fun x => g x ≠ x ∧ o3Cyc g x = x)

private noncomputable def o3Reps {m : ℕ} (g : Perm (Fin m)) : List (Fin m) :=
  (o3RepsFin g).sort (· ≤ ·)

private lemma o3Cyc_pow {m : ℕ} {g : Perm (Fin m)} (hg3 : g ^ 3 = 1) (s : ℕ) (y : Fin m) :
    o3Cyc g ((g ^ s) y) = o3Cyc g y := by
  have hg3' : g * (g * g) = 1 := by simpa [pow_succ, pow_zero, one_mul, mul_assoc] using hg3
  have hcyc_g : ∀ z : Fin m, o3Cyc g (g z) = o3Cyc g z := fun z => by
    have hinv : (g * g) (g z) = z := by
      calc (g * g) (g z) = (g * (g * g)) z := rfl
        _ = z := by rw [hg3', Perm.one_apply]
    dsimp only [o3Cyc]
    change min (g z) (min ((g * g) z) ((g * g) (g z))) = min z (min (g z) ((g * g) z))
    rw [hinv]; ac_rfl
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ', Perm.mul_apply, hcyc_g, ih]

private lemma o3Cyc_idem {m : ℕ} {g : Perm (Fin m)} (hg3 : g ^ 3 = 1) (y : Fin m) :
    o3Cyc g (o3Cyc g y) = o3Cyc g y := by
  rcases le_total y (min (g y) ((g * g) y)) with h1 | h1
  · have hcy : o3Cyc g y = y := min_eq_left h1
    conv_lhs => arg 2; rw [hcy]
  · rcases le_total (g y) ((g * g) y) with h2 | h2
    · have hcy : o3Cyc g y = g y := (min_eq_right h1).trans (min_eq_left h2)
      conv_lhs => arg 2; rw [hcy]
      simpa using o3Cyc_pow hg3 1 y
    · have hcy : o3Cyc g y = (g * g) y := (min_eq_right h1).trans (min_eq_right h2)
      conv_lhs => arg 2; rw [hcy]
      rw [← show g ^ 2 = g * g from pow_two g]
      exact o3Cyc_pow hg3 2 y

private lemma o3_triple_facts {m : ℕ} {g : Perm (Fin m)} (hg3 : g ^ 3 = 1) (hg1 : g ≠ 1) :
    let reps := o3Reps g
    let k := reps.length
    let triple : Fin k → Fin 3 → Fin m := fun i t => (g ^ t.1) reps[i.1]
    1 ≤ k ∧
    (∀ i t, triple i t ∉ o3F g) ∧
    Function.Injective (fun p : Fin k × Fin 3 => triple p.1 p.2) ∧
    (∀ x ∉ o3F g, ∃ i t, triple i t = x) := by
  intro reps k triple
  have hg3' : g * (g * g) = 1 := by simpa [pow_succ, pow_zero, one_mul, mul_assoc] using hg3
  have hreps_nd : reps.Nodup := (o3RepsFin g).sort_nodup _
  have hk_card : k = (o3RepsFin g).card := (o3RepsFin g).length_sort _
  have htriple0 : ∀ i : Fin k, triple i 0 = reps[i.1] := fun i => by simp [triple]
  have htriple1 : ∀ i : Fin k, triple i 1 = g reps[i.1] := fun i => by simp [triple]
  have htriple2 : ∀ i : Fin k, triple i 2 = (g * g) reps[i.1] := fun i => by
    simp [triple, pow_succ, pow_zero, one_mul]
  have hk1 : 1 ≤ k := by
    have hex : ∃ x : Fin m, g x ≠ x := by
      by_contra h; push Not at h; exact hg1 (Equiv.Perm.ext h)
    obtain ⟨x, hx⟩ := hex
    have hrep := order3_orbit_rep hg3 x hx
    have hmem : o3Cyc g x ∈ o3RepsFin g :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hrep.1, o3Cyc_idem hg3 x⟩
    rw [hk_card]; exact Finset.card_pos.2 ⟨o3Cyc g x, hmem⟩
  have hmem_rep : ∀ i : Fin k, g reps[i.1] ≠ reps[i.1] ∧ o3Cyc g reps[i.1] = reps[i.1] := fun i => by
    have hm := (Finset.mem_filter.1 (((o3RepsFin g).mem_sort (· ≤ ·)).1 (List.getElem_mem i.isLt))).2
    exact hm
  have htriple_mem : ∀ i t, triple i t ∉ o3F g := fun i t h => by
    have hne := (hmem_rep i).1
    have hgf : g (triple i t) = triple i t := (Finset.mem_filter.1 h).2
    fin_cases t
    · dsimp only [triple] at hgf; simp only [pow_zero, Perm.one_apply] at hgf; exact hne hgf
    · dsimp only [triple] at hgf; simp only [pow_one] at hgf; exact hne (g.injective hgf)
    · dsimp only [triple] at hgf; simp only [pow_two, Perm.mul_apply] at hgf
      exact hne (g.injective (g.injective hgf))
  have htriple_inj : Function.Injective (fun p : Fin k × Fin 3 => triple p.1 p.2) := by
    rintro ⟨i₁, t₁⟩ ⟨i₂, t₂⟩ heq
    dsimp only at heq
    have hc1 : o3Cyc g (triple i₁ t₁) = reps[i₁.1] :=
      (o3Cyc_pow hg3 t₁.1 reps[i₁.1]).trans (hmem_rep i₁).2
    have hc2 : o3Cyc g (triple i₂ t₂) = reps[i₂.1] :=
      (o3Cyc_pow hg3 t₂.1 reps[i₂.1]).trans (hmem_rep i₂).2
    have hi_val : reps[i₁.1] = reps[i₂.1] := hc1.symm.trans (by rw [heq]; exact hc2)
    have hi_eq : i₁ = i₂ := Fin.ext ((hreps_nd.getElem_inj_iff).1 hi_val)
    subst hi_eq
    have hrep := order3_orbit_rep hg3 reps[i₁.1] (hmem_rep i₁).1
    have hc := (hmem_rep i₁).2
    change o3Cyc g reps[i₁.1] = reps[i₁.1] at hc
    dsimp only [o3Cyc] at hc
    dsimp only at hrep
    rw [hc] at hrep
    fin_cases t₁ <;> fin_cases t₂
    · rfl
    · dsimp only [triple] at heq; simp only [pow_zero, pow_one, Perm.one_apply] at heq; exact False.elim (hrep.2.2.1 heq)
    · dsimp only [triple] at heq; simp only [pow_zero, pow_two, Perm.one_apply] at heq; exact False.elim (hrep.2.2.2.1 heq)
    · dsimp only [triple] at heq; simp only [pow_zero, pow_one, Perm.one_apply] at heq; exact False.elim (hrep.2.2.1 heq.symm)
    · rfl
    · dsimp only [triple] at heq; simp only [pow_one, pow_two] at heq; exact False.elim (hrep.2.2.2.2 heq)
    · dsimp only [triple] at heq; simp only [pow_zero, pow_two, Perm.one_apply] at heq; exact False.elim (hrep.2.2.2.1 heq.symm)
    · dsimp only [triple] at heq; simp only [pow_one, pow_two] at heq; exact False.elim (hrep.2.2.2.2 heq.symm)
    · rfl
  have htriple_cov : ∀ x ∉ o3F g, ∃ i t, triple i t = x := by
    intro x hx
    have hxne : g x ≠ x := by simpa [o3F, Finset.mem_filter] using hx
    have hrep := order3_orbit_rep hg3 x hxne
    have hmem : o3Cyc g x ∈ o3RepsFin g :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hrep.1, o3Cyc_idem hg3 x⟩
    have hmem_l : o3Cyc g x ∈ reps := ((o3RepsFin g).mem_sort (· ≤ ·)).2 hmem
    obtain ⟨i, hi, hir⟩ := List.mem_iff_getElem.1 hmem_l
    rcases le_total x (min (g x) ((g * g) x)) with h1 | h1
    · have hc : o3Cyc g x = x := min_eq_left h1
      exact ⟨⟨i, hi⟩, 0, by dsimp only [triple]; rw [Fin.val_zero, pow_zero, Perm.one_apply]; exact hir.trans hc⟩
    · rcases le_total (g x) ((g * g) x) with h2 | h2
      · have hc : o3Cyc g x = g x := (min_eq_right h1).trans (min_eq_left h2)
        refine ⟨⟨i, hi⟩, 2, ?_⟩
        dsimp only [triple]; simp only [Fin.val_two, pow_two, Perm.mul_apply]; rw [hir, hc]
        change (g * (g * g)) x = x; rw [hg3', Perm.one_apply]
      · have hc : o3Cyc g x = (g * g) x := (min_eq_right h1).trans (min_eq_right h2)
        refine ⟨⟨i, hi⟩, 1, ?_⟩
        dsimp only [triple]; simp only [Fin.val_one, pow_one]; rw [hir, hc]
        change (g * (g * g)) x = x; rw [hg3', Perm.one_apply]
  exact ⟨hk1, htriple_mem, htriple_inj, htriple_cov⟩

lemma centralizer_order3_upper_bound {m : ℕ} {g : Perm (Fin m)}
    (hg3 : g ^ 3 = 1) (hg1 : g ≠ 1) :
    ∃ k : ℕ, 1 ≤ k ∧ 3 * k ≤ m ∧
      (k = 1 → ∃ a b c : Fin m, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ g = cyc3 a b c) ∧
      Nat.card (Subgroup.centralizer ({g} : Set (Perm (Fin m)))) ≤
        3 ^ k * k.factorial * (m - 3 * k).factorial := by
  let F := o3F g
  let reps := o3Reps g
  let k := reps.length
  let triple : Fin k → Fin 3 → Fin m := fun i t => (g ^ t.1) reps[i.1]
  obtain ⟨hk1, htriple_mem, htriple_inj, htriple_cov⟩ := o3_triple_facts hg3 hg1
  have hg3' : g * (g * g) = 1 := by simpa [pow_succ, pow_zero, one_mul, mul_assoc] using hg3
  have hreps_nd : reps.Nodup := (o3RepsFin g).sort_nodup _
  have hF_card : F.card + 3 * k = m := by
    let im := (Finset.univ : Finset (Fin k × Fin 3)).image (fun p => triple p.1 p.2)
    have him_card : im.card = 3 * k := by
      rw [Finset.card_image_of_injective _ htriple_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, mul_comm]
    have hdisj : Disjoint F im := Finset.disjoint_left.2 fun x hxF hxim => by
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hxim
      exact htriple_mem p.1 p.2 hxF
    have huniv : F ∪ im = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases hxF : x ∈ F
      · exact Or.inl hxF
      · obtain ⟨i, t, hit⟩ := htriple_cov x hxF
        exact Or.inr (Finset.mem_image.2 ⟨(i, t), Finset.mem_univ _, hit⟩)
    rw [← him_card, ← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ, Fintype.card_fin]
  have h3k_le : 3 * k ≤ m := by omega
  have hF_sub : F.card = m - 3 * k := by omega
  have hk_cyc3 : k = 1 → ∃ a b c : Fin m, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ g = cyc3 a b c := by
    intro hk_eq
    have h0lt : 0 < k := by omega
    let i0 : Fin k := ⟨0, h0lt⟩
    let a := triple i0 0
    let b := triple i0 1
    let c := triple i0 2
    have hab : a ≠ b := fun h => by
      have h' : (fun p : Fin k × Fin 3 => triple p.1 p.2) (i0, 0) =
          (fun p : Fin k × Fin 3 => triple p.1 p.2) (i0, 1) := h
      have hv := congrArg Fin.val (Prod.ext_iff.1 (htriple_inj h')).2; simp at hv
    have hac : a ≠ c := fun h => by
      have h' : (fun p : Fin k × Fin 3 => triple p.1 p.2) (i0, 0) =
          (fun p : Fin k × Fin 3 => triple p.1 p.2) (i0, 2) := h
      have hv := congrArg Fin.val (Prod.ext_iff.1 (htriple_inj h')).2; simp at hv
    have hbc : b ≠ c := fun h => by
      have h' : (fun p : Fin k × Fin 3 => triple p.1 p.2) (i0, 1) =
          (fun p : Fin k × Fin 3 => triple p.1 p.2) (i0, 2) := h
      have hv := congrArg Fin.val (Prod.ext_iff.1 (htriple_inj h')).2; simp at hv
    refine ⟨a, b, c, hab, hac, hbc, ?_⟩
    apply Equiv.Perm.ext; intro x
    by_cases hxF : x ∈ F
    · have hgx : g x = x := (Finset.mem_filter.1 hxF).2
      have hxa : x ≠ a := fun h => by rw [h] at hxF; exact htriple_mem i0 0 hxF
      have hxb : x ≠ b := fun h => by rw [h] at hxF; exact htriple_mem i0 1 hxF
      have hxc : x ≠ c := fun h => by rw [h] at hxF; exact htriple_mem i0 2 hxF
      rw [hgx, cyc3_other hxa hxb hxc]
    · obtain ⟨i, t, rfl⟩ := htriple_cov x hxF
      have hi_lt : i.1 < k := i.isLt
      have hi_eq : i = i0 := Fin.ext (by change i.1 = 0; omega)
      subst hi_eq
      have ha_eq : a = reps[i0.1] := by simp [a, triple]
      have hb_eq : b = g reps[i0.1] := by simp [b, triple]
      have hc_eq : c = (g * g) reps[i0.1] := by simp [c, triple, pow_succ, pow_zero, one_mul]
      fin_cases t
      · dsimp only [triple]; rw [pow_zero, Perm.one_apply]
        rw [← hb_eq, ← ha_eq]
        exact (cyc3_fst hab hac hbc).symm
      · dsimp only [triple]; rw [pow_one]
        rw [show g (g reps[i0.1]) = (g * g) reps[i0.1] from rfl, ← hc_eq, ← hb_eq]
        exact (cyc3_snd hab hac hbc).symm
      · dsimp only [triple]; rw [pow_two]
        change g ((g * g) reps[i0.1]) = cyc3 a b c ((g * g) reps[i0.1])
        have hga : g ((g * g) reps[i0.1]) = reps[i0.1] := by
          change (g * (g * g)) reps[i0.1] = reps[i0.1]; rw [hg3', Perm.one_apply]
        rw [hga, ← hc_eq, ← ha_eq]
        exact (cyc3_thd hab hac hbc).symm
  have hcomm_pow : ∀ {σ : Perm (Fin m)}, σ * g = g * σ → ∀ s : ℕ, σ * g ^ s = g ^ s * σ := by
    intro σ hcomm s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, hcomm, ← mul_assoc]
  have hF_inv : ∀ {σ : Perm (Fin m)}, σ * g = g * σ → ∀ x : Fin m, x ∈ F ↔ σ x ∈ F := by
    intro σ hcomm x
    simp only [F, o3F, Finset.mem_filter, Finset.mem_univ, true_and]
    have hgx := congrArg (fun p : Perm (Fin m) => p x) hcomm
    simp only [Perm.mul_apply] at hgx
    constructor <;> intro hx
    · rw [← hgx, hx]
    · exact σ.injective (hgx.trans hx)
  let qPos (σ : Perm (Fin m)) (hcomm : σ * g = g * σ) (i : Fin k) : Fin k × Fin 3 :=
    have hσ_nF : σ reps[i.1] ∉ F := fun h => htriple_mem i 0 ((hF_inv hcomm reps[i.1]).2 h)
    ⟨(htriple_cov (σ reps[i.1]) hσ_nF).choose,
     (htriple_cov (σ reps[i.1]) hσ_nF).choose_spec.choose⟩
  have hqPos_eq : ∀ (σ : Perm (Fin m)) (hcomm : σ * g = g * σ) (i : Fin k),
      triple (qPos σ hcomm i).1 (qPos σ hcomm i).2 = σ reps[i.1] := fun σ hcomm i =>
    have hσ_nF : σ reps[i.1] ∉ F := fun h => htriple_mem i 0 ((hF_inv hcomm reps[i.1]).2 h)
    (htriple_cov (σ reps[i.1]) hσ_nF).choose_spec.choose_spec
  let invPerm : Subgroup.centralizer ({g} : Set (Perm (Fin m))) →
      Perm F × (Fin k → Fin 3) × Perm (Fin k) := fun ⟨σ, hσ⟩ =>
    have hcomm : σ * g = g * σ := (Subgroup.mem_centralizer_iff.1 hσ g rfl).symm
    let pF : Perm F :=
      { toFun := fun ⟨x, hx⟩ => ⟨σ x, (hF_inv hcomm x).1 hx⟩
        invFun := fun ⟨y, hy⟩ => ⟨σ⁻¹ y, (hF_inv hcomm (σ⁻¹ y)).2 (by simpa using hy)⟩
        left_inv := fun ⟨x, _⟩ => by ext; simp
        right_inv := fun ⟨y, _⟩ => by ext; simp }
    have hpK_inj : Function.Injective (fun i => (qPos σ hcomm i).1) := fun i₁ i₂ hij => by
      dsimp only at hij
      let t₁ := (qPos σ hcomm i₁).2
      let t₂ := (qPos σ hcomm i₂).2
      let d := t₁.1 + 3 - t₂.1
      have hd_add : d + t₂.1 = t₁.1 + 3 := by omega
      have h1 : σ reps[i₁.1] = (g ^ t₁.1) reps[(qPos σ hcomm i₁).1.1] := (hqPos_eq σ hcomm i₁).symm
      have h2 : σ reps[i₂.1] = (g ^ t₂.1) reps[(qPos σ hcomm i₂).1.1] := (hqPos_eq σ hcomm i₂).symm
      have hrep_q : reps[(qPos σ hcomm i₁).1.1] = reps[(qPos σ hcomm i₂).1.1] :=
        congrArg (fun j : Fin k => reps[j.1]) hij
      have hstep : σ reps[i₁.1] = (g ^ d) (σ reps[i₂.1]) := by
        rw [h1, h2, hrep_q, ← Perm.mul_apply, ← pow_add, hd_add, pow_add, hg3, mul_one]
      have hcomm_d := congrArg (fun p : Perm (Fin m) => p reps[i₂.1]) (hcomm_pow hcomm d)
      simp only [Perm.mul_apply] at hcomm_d
      rw [← hcomm_d] at hstep
      have hrel : reps[i₁.1] = (g ^ d) reps[i₂.1] := σ.injective hstep
      have hcyc_r : ∀ i : Fin k, o3Cyc g reps[i.1] = reps[i.1] := fun i =>
        (Finset.mem_filter.1 (((o3RepsFin g).mem_sort (· ≤ ·)).1 (List.getElem_mem i.isLt))).2.2
      have hc1 : reps[i₁.1] = reps[i₂.1] := by
        calc reps[i₁.1] = o3Cyc g reps[i₁.1] := (hcyc_r i₁).symm
          _ = o3Cyc g ((g ^ d) reps[i₂.1]) := by rw [hrel]
          _ = o3Cyc g reps[i₂.1] := o3Cyc_pow hg3 d reps[i₂.1]
          _ = reps[i₂.1] := hcyc_r i₂
      exact Fin.ext ((hreps_nd.getElem_inj_iff).1 hc1)
    (pF, fun i => (qPos σ hcomm i).2, Equiv.ofBijective _ ((Finite.injective_iff_bijective).1 hpK_inj))
  have hinvPerm_inj : Function.Injective invPerm := by
    rintro ⟨σ₁, hσ₁⟩ ⟨σ₂, hσ₂⟩ heq
    have hF_eq : ∀ x ∈ F, σ₁ x = σ₂ x := fun x hx => congrArg (fun t => (t.1 ⟨x, hx⟩).1) heq
    have hcomm₁ : σ₁ * g = g * σ₁ := (Subgroup.mem_centralizer_iff.1 hσ₁ g rfl).symm
    have hcomm₂ : σ₂ * g = g * σ₂ := (Subgroup.mem_centralizer_iff.1 hσ₂ g rfl).symm
    have hrep_eq : ∀ i : Fin k, σ₁ reps[i.1] = σ₂ reps[i.1] := fun i => by
      have ht_eq : (qPos σ₁ hcomm₁ i).2 = (qPos σ₂ hcomm₂ i).2 := congrArg (fun t => t.2.1 i) heq
      have hk_eq : (qPos σ₁ hcomm₁ i).1 = (qPos σ₂ hcomm₂ i).1 := congrArg (fun t => t.2.2 i) heq
      rw [← hqPos_eq σ₁ hcomm₁ i, ← hqPos_eq σ₂ hcomm₂ i, hk_eq, ht_eq]
    have hpow_eq : ∀ (s : ℕ) (i : Fin k), σ₁ ((g ^ s) reps[i.1]) = σ₂ ((g ^ s) reps[i.1]) := fun s i => by
      have h1 := congrArg (fun p : Perm (Fin m) => p reps[i.1]) (hcomm_pow hcomm₁ s)
      have h2 := congrArg (fun p : Perm (Fin m) => p reps[i.1]) (hcomm_pow hcomm₂ s)
      simp only [Perm.mul_apply] at h1 h2
      rw [h1, h2, hrep_eq i]
    apply Subtype.ext
    apply Equiv.Perm.ext; intro x
    by_cases hxF : x ∈ F
    · exact hF_eq x hxF
    · obtain ⟨i, t, rfl⟩ := htriple_cov x hxF
      exact hpow_eq t.1 i
  refine ⟨k, hk1, h3k_le, hk_cyc3, ?_⟩
  have hcard_le := Nat.card_le_card_of_injective invPerm hinvPerm_inj
  have h1 : Nat.card (Perm F) = (m - 3 * k).factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_coe, hF_sub]
  have h2 : Nat.card (Fin k → Fin 3) = 3 ^ k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
  have h3 : Nat.card (Perm (Fin k)) = k.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rw [Nat.card_prod, Nat.card_prod, h1, h2, h3] at hcard_le
  calc Nat.card (Subgroup.centralizer ({g} : Set (Perm (Fin m))))
      ≤ (m - 3 * k).factorial * (3 ^ k * k.factorial) := hcard_le
    _ = 3 ^ k * k.factorial * (m - 3 * k).factorial := by ring

lemma nat_pow3_fact_lt {m k : ℕ} (hm : 7 ≤ m) (hk : 2 ≤ k) (h3k : 3 * k ≤ m) :
    2 * (3 ^ k * k.factorial * (m - 3 * k).factorial) < 3 * (m - 3).factorial := by
  have hbase_k : ∀ j : ℕ, 3 ≤ j →
      2 * (3 ^ j * j.factorial) < 3 * (3 * j - 3).factorial := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ r hr ih =>
      have hstep1 : 3 * (r + 1) ≤ (3 * r) * (3 * r - 1) * (3 * r - 2) := by
        obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
        have h1 : 3 * (3 + s) - 1 = 3 * s + 8 := by omega
        have h2 : 3 * (3 + s) - 2 = 3 * s + 7 := by omega
        rw [h1, h2]
        have hprod1 : 3 * (3 + s) ≤ 3 * (3 + s) * (3 * s + 8) := Nat.le_mul_of_pos_right _ (by omega)
        nlinarith
      have hsub : 3 * (r + 1) - 3 = (3 * r - 3) + 3 := by omega
      have hfac_eq : (3 * (r + 1) - 3).factorial =
          (3 * r) * (3 * r - 1) * (3 * r - 2) * (3 * r - 3).factorial := by
        rw [hsub]
        have h1 : (3 * r - 3) + 3 = ((3 * r - 3) + 2) + 1 := by omega
        have h2 : (3 * r - 3) + 2 = ((3 * r - 3) + 1) + 1 := by omega
        rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ, Nat.factorial_succ]
        have ha : (3 * r - 3) + 2 + 1 = 3 * r := by omega
        have hb : (3 * r - 3) + 1 + 1 = 3 * r - 1 := by omega
        have hc : (3 * r - 3) + 1 = 3 * r - 2 := by omega
        rw [ha, hb, hc]; ring
      calc 2 * (3 ^ (r + 1) * (r + 1).factorial)
          = (3 * (r + 1)) * (2 * (3 ^ r * r.factorial)) := by
              rw [pow_succ, Nat.factorial_succ]; ring
        _ < (3 * (r + 1)) * (3 * (3 * r - 3).factorial) :=
              Nat.mul_lt_mul_of_pos_left ih (by omega)
        _ = 3 * ((3 * (r + 1)) * (3 * r - 3).factorial) := by ring
        _ ≤ 3 * (((3 * r) * (3 * r - 1) * (3 * r - 2)) * (3 * r - 3).factorial) :=
              Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ hstep1)
        _ = 3 * (3 * (r + 1) - 3).factorial := by rw [← hfac_eq]
  have hbase_m : 2 * (3 ^ k * k.factorial * (max 7 (3 * k) - 3 * k).factorial) <
      3 * (max 7 (3 * k) - 3).factorial := by
    by_cases hk2 : k = 2
    · subst hk2; decide
    · have hk3 : 3 ≤ k := by omega
      have hm_eq : max 7 (3 * k) = 3 * k := Nat.max_eq_right (by omega)
      rw [hm_eq, Nat.sub_self, Nat.factorial_zero, mul_one]
      exact hbase_k k hk3
  have hm_ge : max 7 (3 * k) ≤ m := max_le hm h3k
  clear hm h3k
  induction m, hm_ge using Nat.le_induction with
  | base => exact hbase_m
  | succ t ht ih =>
    have _h7t : 7 ≤ t := le_trans (le_max_left _ _) ht
    have _h3kt : 3 * k ≤ t := le_trans (le_max_right _ _) ht
    have hsub_t : t + 1 - 3 * k = (t - 3 * k) + 1 := by omega
    have hsub_3 : t + 1 - 3 = (t - 3) + 1 := by omega
    rw [hsub_t, Nat.factorial_succ, hsub_3, Nat.factorial_succ]
    have h1 : (t - 3 * k + 1) * (2 * (3 ^ k * k.factorial * (t - 3 * k).factorial)) <
        (t - 3 * k + 1) * (3 * (t - 3).factorial) :=
      Nat.mul_lt_mul_of_pos_left ih (by omega)
    have h2 : (t - 3 * k + 1) * (3 * (t - 3).factorial) ≤ (t - 3 + 1) * (3 * (t - 3).factorial) :=
      Nat.mul_le_mul_right _ (by omega)
    calc 2 * (3 ^ k * k.factorial * ((t - 3 * k + 1) * (t - 3 * k).factorial))
        = (t - 3 * k + 1) * (2 * (3 ^ k * k.factorial * (t - 3 * k).factorial)) := by ring
      _ < (t - 3 * k + 1) * (3 * (t - 3).factorial) := h1
      _ ≤ (t - 3 + 1) * (3 * (t - 3).factorial) := h2
      _ = 3 * ((t - 3 + 1) * (t - 3).factorial) := by ring

end Order3Centralizer

end GaloisGroups.E2E.Primitive
