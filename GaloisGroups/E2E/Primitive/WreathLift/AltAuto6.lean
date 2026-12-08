import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.AltAuto
import GaloisGroups.E2E.Primitive.WreathLift.AltAuto6Defs

/-!
# Index-`6` Subgroups of `A_6` and Complete Index-`m` Classification (`AltAuto6`)

Provides:
1. `alt_index_six_sub_classified`: every index-`6` subgroup of `alternatingGroup (Fin 6)` is
   either `altPointStab 6 x₀` or `A_6`-conjugate to `psl25Alt`.
2. `permPointStab`, `card_permPointStab`, `altPointStab_eq_comap_permPointStab`,
   `normalizer_altPointStab_eq_permPointStab`, `alt_le_subgroup_cases`, `permPointStab_conj_alt`,
   `giant_pointStab_conj`.
3. `giant_index_m_sub_classified` and `giant_index_six_sub_classified`: complete classification of
   index-`m` subgroups of any giant `G` (`A_m ≤ G ≤ S_m`) for all `5 ≤ m`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset
open GaloisGroups.E2E.Primitive.SimpleQuotients

/-! ## 3. Index-`6` Classification in `A_6` -/

section IndexSixAlt

private lemma fin6_odd_case1 : Equiv.Perm.sign (Equiv.swap (0 : Fin 6) 5) = -1 :=
  Perm.sign_swap (by decide)

private lemma fin6_odd_case2 : Equiv.Perm.sign (Equiv.swap (2 : Fin 6) 3 * w0_6) = -1 := by
  rw [map_mul, Perm.sign_swap (by decide), Equiv.Perm.mem_alternatingGroup.1 w0_6_mem_alt]
  decide

private lemma fin6_odd_case3 :
    Equiv.Perm.sign (Equiv.swap (0 : Fin 6) 5 * Equiv.swap 1 2 * Equiv.swap 3 4) = -1 := by
  rw [map_mul, map_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide),
    Perm.sign_swap (by decide)]
  decide

private lemma fin6_odd_case4 :
    Equiv.Perm.sign (Equiv.swap (0 : Fin 6) 5 * Equiv.swap 1 3 * Equiv.swap 2 4) = -1 := by
  rw [map_mul, map_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide),
    Perm.sign_swap (by decide)]
  decide

theorem alt_index_six_sub_classified (H : Subgroup (alternatingGroup (Fin 6)))
    (hidx : H.index = 6) :
    (∃ x₀ : Fin 6, H = altPointStab 6 x₀) ∨
      ∃ g : alternatingGroup (Fin 6),
        H.map (MulAut.conj g).toMonoidHom = psl25Alt := by
  classical
  have hcardA6 : Nat.card (alternatingGroup (Fin 6)) = 360 := by
    have hc := card_alt_eq_half_fact (m := 6) (by decide)
    have hf6 : Nat.factorial 6 = 720 := by decide
    rw [hf6] at hc; omega
  have hcardH : Nat.card H = 60 := by
    have hm := Subgroup.index_mul_card H
    rw [hidx, hcardA6] at hm; omega
  let finOrb (K : Subgroup (alternatingGroup (Fin 6))) (x : Fin 6) : Finset (Fin 6) :=
    Finset.univ.filter (fun y => ∃ g ∈ K, g.1 x = y)
  have horb_mem : ∀ K x, x ∈ finOrb K x := fun K x =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (1 : alternatingGroup (Fin 6)), K.one_mem, rfl⟩
  have horb_inv : ∀ K x g, g ∈ K → ∀ y ∈ finOrb K x, g.1 y ∈ finOrb K x := by
    intro K x g hg y hy
    obtain ⟨k, hk, hkx⟩ := (Finset.mem_filter.1 hy).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, g * k, K.mul_mem hg hk,
      by change (g.1 * k.1) x = _; rw [Perm.mul_apply, hkx]⟩
  have horb_dvd : ∀ (K : Subgroup (alternatingGroup (Fin 6))) x,
      (finOrb K x).card ∣ Nat.card K := by
    intro K x
    let Kx : Subgroup K := (altPointStab 6 x).comap K.subtype
    let f : K ⧸ Kx → finOrb K x :=
      Quotient.lift (fun g : K => ⟨g.1.1 x, Finset.mem_filter.2 ⟨Finset.mem_univ _, g.1, g.2, rfl⟩⟩)
        fun g₁ g₂ hr => by
          replace hr : g₁⁻¹ * g₂ ∈ Kx := QuotientGroup.leftRel_apply.1 hr
          have hmem : (g₁.1.1⁻¹ * g₂.1.1) x = x := hr
          apply Subtype.ext; change g₁.1.1 x = g₂.1.1 x
          have h1 := congrArg g₁.1.1 hmem
          rw [Perm.mul_apply, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at h1
          exact h1.symm
    have hf_bij : Function.Bijective f := by
      refine ⟨fun q₁ q₂ h => ?_, fun ⟨y, hy⟩ => ?_⟩
      · induction q₁ using Quotient.inductionOn' with | _ g₁ =>
        induction q₂ using Quotient.inductionOn' with | _ g₂ =>
        apply Quotient.sound'
        rw [QuotientGroup.leftRel_apply]
        change (g₁.1.1⁻¹ * g₂.1.1) x = x
        rw [Perm.mul_apply]
        exact g₁.1.1.injective (by
          rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
          exact (congrArg Subtype.val h).symm)
      · obtain ⟨g, hg, hgx⟩ := (Finset.mem_filter.1 hy).2
        exact ⟨Quotient.mk'' ⟨g, hg⟩, Subtype.ext hgx⟩
    have hcard_eq : (finOrb K x).card = Kx.index := by
      have hc := Nat.card_congr (Equiv.ofBijective f hf_bij)
      have hFinOrb : Nat.card ↥(finOrb K x) = (finOrb K x).card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      exact hFinOrb.symm.trans hc.symm
    have hmul := Subgroup.index_mul_card Kx
    rw [← hcard_eq] at hmul
    exact ⟨Nat.card Kx, hmul.symm⟩
  by_cases htrans : ∀ x : Fin 6, (finOrb H x).card = 6
  · have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
    obtain ⟨c, hc_ord⟩ := @exists_prime_orderOf_dvd_card' _ _ _ 5 hp5
      (by rw [hcardH]; decide : 5 ∣ Nat.card H)
    let c₁ : Perm (Fin 6) := c.1.1
    have hc1_pow5 : c₁ ^ 5 = 1 := by
      have h := pow_orderOf_eq_one c
      rw [hc_ord] at h
      have hv := congrArg (fun x : H => x.1.1) h
      simpa [c₁] using hv
    have hc1_ne1 : c₁ ≠ 1 := fun h1 => by
      have hc1' : c = 1 := Subtype.ext (Subtype.ext h1)
      rw [hc1', orderOf_one] at hc_ord
      revert hc_ord; decide
    obtain ⟨a, ha_ne⟩ : ∃ a : Fin 6, c₁ a ≠ a := by
      by_contra h; push Not at h; exact hc1_ne1 (Equiv.Perm.ext h)
    have hcycle_lt : ∀ i j : Fin 5, i.1 < j.1 → (c₁ ^ i.1) a ≠ (c₁ ^ j.1) a := fun i j hlt hij => by
      let d := j.1 - i.1
      have hd_pos : 0 < d := by omega
      have hd_lt5 : d < 5 := by omega
      have hcd : (c₁ ^ d) a = a := by
        have hinv := congrArg (fun x : Fin 6 => (c₁ ^ i.1)⁻¹ x) hij
        rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply] at hinv
        have hmul : (c₁ ^ i.1)⁻¹ * (c₁ ^ j.1) = c₁ ^ d := by
          rw [inv_mul_eq_iff_eq_mul, ← pow_add, show i.1 + d = j.1 from by omega]
        rw [← Perm.mul_apply, hmul] at hinv
        exact hinv.symm
      have hpow_mul : ∀ m : ℕ, (c₁ ^ (d * m)) a = a := fun m => by
        induction m with
        | zero => rfl
        | succ m ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hcd, ih]
      have h1_mod : ∀ u : ℕ, d * u % 5 = 1 → False := fun u hu => by
        have hc_eq := hpow_mul u
        conv_lhs at hc_eq => rw [← Nat.div_add_mod (d * u) 5]
        rw [pow_add, pow_mul, hc1_pow5, one_pow, one_mul, hu, pow_one] at hc_eq
        exact ha_ne hc_eq
      rcases show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 by omega with hd | hd | hd | hd
      · exact h1_mod 1 (by rw [hd])
      · exact h1_mod 3 (by rw [hd])
      · exact h1_mod 2 (by rw [hd])
      · exact h1_mod 4 (by rw [hd])
    have hcycle_inj : Function.Injective (fun k : Fin 5 => (c₁ ^ k.1) a) := fun i j hij => by
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · exact False.elim (hcycle_lt i j hlt hij)
      · exact Fin.ext heq
      · exact False.elim (hcycle_lt j i hgt hij.symm)
    let orbC : Finset (Fin 6) := Finset.univ.image (fun k : Fin 5 => (c₁ ^ k.1) a)
    have horbC_card : orbC.card = 5 := by
      rw [Finset.card_image_of_injective _ hcycle_inj, Finset.card_univ, Fintype.card_fin]
    have hcomp_card : (Finset.univ \ orbC).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, horbC_card]
    obtain ⟨f₀, hf₀⟩ := Finset.card_eq_one.1 hcomp_card
    have hf₀_not : f₀ ∉ orbC := (Finset.mem_sdiff.1 (hf₀ ▸ Finset.mem_singleton_self f₀)).2
    have hc1_fix : c₁ f₀ = f₀ := by
      by_contra hne
      have hmem : c₁ f₀ ∈ orbC := by
        by_contra hn
        have heq := Finset.mem_singleton.1 (hf₀ ▸ Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hn⟩)
        exact hne heq
      obtain ⟨k, _, hk⟩ := Finset.mem_image.1 hmem
      have hk_inv : c₁ ((c₁ ^ ((k.1 + 4) % 5)) a) = (c₁ ^ k.1) a := by
        have hstep : ((k.1 + 4) % 5 + 1) % 5 = k.1 := by omega
        have hmod := Nat.div_add_mod ((k.1 + 4) % 5 + 1) 5
        rw [← Perm.mul_apply, ← pow_succ', ← hmod, pow_add, pow_mul, hc1_pow5, one_pow,
          one_mul, hstep]
      have hfeq : f₀ = (c₁ ^ ((k.1 + 4) % 5)) a := c₁.injective (hk.symm.trans hk_inv.symm)
      exact hf₀_not (hfeq ▸ Finset.mem_image.2 ⟨⟨(k.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩,
        Finset.mem_univ _, rfl⟩)
    let toF : Fin 6 → Fin 6 := fun x => if hx : x.1 < 5 then (c₁ ^ x.1) a else f₀
    have htoF_inj : Function.Injective toF := fun x y hxy => by
      by_cases hx : x.1 < 5 <;> by_cases hy : y.1 < 5
      · simp only [toF, hx, hy, ↓reduceDIte] at hxy
        have heq := hcycle_inj (show (c₁ ^ (⟨x.1, hx⟩ : Fin 5).1) a =
          (c₁ ^ (⟨y.1, hy⟩ : Fin 5).1) a from hxy)
        exact Fin.ext (congrArg (fun z : Fin 5 => z.1) heq)
      · simp only [toF, hx, hy, ↓reduceDIte] at hxy
        exact False.elim (hf₀_not (hxy ▸ Finset.mem_image.2 ⟨⟨x.1, hx⟩, Finset.mem_univ _, rfl⟩))
      · simp only [toF, hx, hy, ↓reduceDIte] at hxy
        exact False.elim (hf₀_not (hxy.symm ▸ Finset.mem_image.2 ⟨⟨y.1, hy⟩, Finset.mem_univ _, rfl⟩))
      · have hx5 : x.1 = 5 := by omega
        have hy5 : y.1 = 5 := by omega
        exact Fin.ext (hx5.trans hy5.symm)
    let σ₀ : Perm (Fin 6) := Equiv.ofBijective toF (Finite.injective_iff_bijective.1 htoF_inj)
    have hσ₀_conj : σ₀⁻¹ * c₁ * σ₀ = g5_6 := by
      rw [mul_assoc, inv_mul_eq_iff_eq_mul]
      apply Equiv.Perm.ext; intro x
      rw [Perm.mul_apply, Perm.mul_apply]
      change c₁ (toF x) = toF (g5_6 x)
      fin_cases x
      · change c₁ (toF 0) = toF (g5_6 0); rw [show g5_6 0 = 1 from rfl]
        dsimp only [toF]; rw [dite_eq_left (by decide), dite_eq_left (by decide)]
        simp only [Fin.val_zero, Fin.val_one]; rw [← Perm.mul_apply, ← pow_succ']
      · change c₁ (toF 1) = toF (g5_6 1); rw [show g5_6 1 = 2 from rfl]
        dsimp only [toF]; rw [dite_eq_left (by decide), dite_eq_left (by decide)]
        simp only [Fin.val_one, Fin.val_two]; rw [← Perm.mul_apply, ← pow_succ']
      · change c₁ (toF 2) = toF (g5_6 2); rw [show g5_6 2 = 3 from rfl]
        dsimp only [toF]; rw [dite_eq_left (by decide), dite_eq_left (by decide)]
        rw [show (2 : Fin 6).1 = 2 from rfl, show (3 : Fin 6).1 = 3 from rfl, ← Perm.mul_apply, ← pow_succ']
      · change c₁ (toF 3) = toF (g5_6 3); rw [show g5_6 3 = 4 from rfl]
        dsimp only [toF]; rw [dite_eq_left (by decide), dite_eq_left (by decide)]
        rw [show (3 : Fin 6).1 = 3 from rfl, show (4 : Fin 6).1 = 4 from rfl, ← Perm.mul_apply, ← pow_succ']
      · change c₁ (toF 4) = toF (g5_6 4); rw [show g5_6 4 = 0 from rfl]
        dsimp only [toF]
        rw [dite_eq_left (by decide), dite_eq_left (by decide), show (4 : Fin 6).1 = 4 from rfl,
          Fin.val_zero, ← Perm.mul_apply, ← pow_succ', hc1_pow5, Perm.one_apply, pow_zero, Perm.one_apply]
      · change c₁ (toF 5) = toF (g5_6 5); rw [show g5_6 5 = 5 from rfl]
        dsimp only [toF]; rw [dite_eq_right (by decide), hc1_fix]
    have hτ_ex : ∃ (τ : alternatingGroup (Fin 6)) (p : H), τ.1⁻¹ * p.1.1 * τ.1 = g5_6 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with hpos | hneg
      · exact ⟨⟨σ₀, Equiv.Perm.mem_alternatingGroup.2 hpos⟩, c, hσ₀_conj⟩
      · have hτ_alt : σ₀ * tPGL_6⁻¹ ∈ alternatingGroup (Fin 6) := by
          rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hneg, tPGL_6_sign]; decide
        refine ⟨⟨σ₀ * tPGL_6⁻¹, hτ_alt⟩, c ^ 3, ?_⟩
        have hcp : (c ^ 3).1.1 = c₁ ^ 3 := by simp [c₁]
        have hpow : (σ₀⁻¹ * c₁ * σ₀) ^ 3 = σ₀⁻¹ * (c₁ * c₁ * c₁) * σ₀ := by
          rw [pow_succ, pow_two]; group
        have hc3 : c₁ ^ 3 = c₁ * c₁ * c₁ := by rw [pow_succ, pow_two]
        rw [hcp]
        calc (σ₀ * tPGL_6⁻¹)⁻¹ * c₁ ^ 3 * (σ₀ * tPGL_6⁻¹)
            = tPGL_6 * (σ₀⁻¹ * (c₁ * c₁ * c₁) * σ₀) * tPGL_6⁻¹ := by
              rw [hc3, mul_inv_rev, inv_inv]; group
          _ = tPGL_6 * (σ₀⁻¹ * c₁ * σ₀) ^ 3 * tPGL_6⁻¹ := by rw [← hpow]
          _ = tPGL_6 * g5_6 ^ 3 * tPGL_6⁻¹ := by rw [hσ₀_conj]
          _ = g5_6 := tPGL_6_conj_g5_cubed
    obtain ⟨gτ, p_c, hp_conj⟩ := hτ_ex
    let H' : Subgroup (alternatingGroup (Fin 6)) := H.map (MulAut.conj gτ⁻¹).toMonoidHom
    have hH'_card : Nat.card H' = 60 := by
      rw [← hcardH]
      exact (Nat.card_congr (Equiv.ofBijective
        (fun x : H => (⟨(MulAut.conj gτ⁻¹).toMonoidHom x.1, ⟨x.1, x.2, rfl⟩⟩ : H'))
        ⟨fun x y h => Subtype.ext ((MulAut.conj gτ⁻¹).injective (congrArg Subtype.val h)),
         fun ⟨y, x, hx, hy⟩ => ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩)).symm
    have hH'_trans : ∀ x : Fin 6, (finOrb H' x).card = 6 := fun x => by
      have heq : finOrb H' x = Finset.univ := by
        apply Finset.eq_univ_iff_forall.2
        intro y
        have hmem_orb : gτ.1 y ∈ finOrb H (gτ.1 x) := by
          have hcH : (finOrb H (gτ.1 x)).card = Fintype.card (Fin 6) :=
            (htrans (gτ.1 x)).trans (Fintype.card_fin 6).symm
          have heqH := Finset.eq_univ_of_card _ hcH
          rw [heqH]; exact Finset.mem_univ _
        obtain ⟨g, hg, hgx⟩ := (Finset.mem_filter.1 hmem_orb).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (MulAut.conj gτ⁻¹).toMonoidHom g, ⟨g, hg, rfl⟩, ?_⟩
        change (gτ.1⁻¹ * g.1 * gτ.1) x = y
        rw [Perm.mul_apply, Perm.mul_apply, hgx]
        exact gτ.1.injective (by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply])
      rw [heq, Finset.card_univ, Fintype.card_fin]
    let g5Alt : alternatingGroup (Fin 6) := ⟨g5_6, g5_6_mem_alt⟩
    have hg5_in : g5Alt ∈ H' := by
      refine ⟨p_c.1, p_c.2, Subtype.ext ?_⟩
      change gτ.1⁻¹ * p_c.1.1 * gτ.1 = g5_6
      exact hp_conj
    let S5 : Subgroup (alternatingGroup (Fin 6)) := H' ⊓ altPointStab 6 5
    have hS5_card : Nat.card S5 = 10 := by
      let S5H : Subgroup H' := (altPointStab 6 5).comap H'.subtype
      let qf : H' ⧸ S5H → Fin 6 :=
        Quotient.lift (fun g : H' => g.1.1 5) fun g₁ g₂ hr => by
          replace hr : g₁⁻¹ * g₂ ∈ S5H := QuotientGroup.leftRel_apply.1 hr
          have hmem : (g₁.1⁻¹ * g₂.1).1 5 = 5 := hr
          rw [Subgroup.coe_mul, Subgroup.coe_inv, Perm.mul_apply] at hmem
          have h1 := congrArg g₁.1.1 hmem
          rw [← Perm.mul_apply, show g₁.1.1 * g₁.1.1⁻¹ = 1 from mul_inv_cancel _, Perm.one_apply] at h1
          exact h1.symm
      have hqf_bij : Function.Bijective qf := by
        refine ⟨fun q₁ q₂ h => ?_, fun y => ?_⟩
        · induction q₁ using Quotient.inductionOn' with | _ g₁ =>
          induction q₂ using Quotient.inductionOn' with | _ g₂ =>
          apply Quotient.sound'
          rw [QuotientGroup.leftRel_apply]
          change (g₁.1.1⁻¹ * g₂.1.1) 5 = 5
          rw [Perm.mul_apply]
          exact g₁.1.1.injective (by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]; exact h.symm)
        · have hy_orb : y ∈ finOrb H' 5 := by
            have hc6 : (finOrb H' 5).card = Fintype.card (Fin 6) :=
              (hH'_trans 5).trans (Fintype.card_fin 6).symm
            have heq := Finset.eq_univ_of_card _ hc6
            rw [heq]; exact Finset.mem_univ _
          obtain ⟨g, hg, hgx⟩ := (Finset.mem_filter.1 hy_orb).2
          exact ⟨Quotient.mk'' ⟨g, hg⟩, hgx⟩
      have hS5H_idx : S5H.index = 6 := by
        have hc := Nat.card_congr (Equiv.ofBijective qf hqf_bij)
        have hF : Nat.card (Fin 6) = 6 := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
        exact hc.trans hF
      have hcS5 : Nat.card S5 = Nat.card S5H := by
        let e : S5 ≃ S5H :=
          { toFun := fun ⟨g, hg⟩ => ⟨⟨g, hg.1⟩, hg.2⟩
            invFun := fun ⟨⟨g, hg1⟩, hg2⟩ => ⟨g, hg1, hg2⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
        exact Nat.card_congr e
      have hm := Subgroup.index_mul_card S5H
      rw [hS5H_idx, hH'_card] at hm
      omega
    have hg5_S5 : Subgroup.zpowers g5Alt ≤ S5 := by
      rw [Subgroup.zpowers_le]
      exact ⟨hg5_in, show g5_6 5 = 5 from rfl⟩
    have hg5_ord : orderOf g5Alt = 5 :=
      @orderOf_eq_prime _ _ g5Alt 5 hp5 (Subtype.ext g5_6_pow5) fun h1 => by
        have hv := congrArg (fun x : alternatingGroup (Fin 6) => x.1 0) h1
        revert hv; decide
    have hg5_card : Nat.card (Subgroup.zpowers g5Alt) = 5 := by
      rw [Nat.card_zpowers, hg5_ord]
    obtain ⟨r, hrS5, hr_notin⟩ : ∃ r : alternatingGroup (Fin 6),
        r ∈ S5 ∧ r ∉ Subgroup.zpowers g5Alt := by
      by_contra h; push Not at h
      have hle : S5 ≤ Subgroup.zpowers g5Alt := fun x hx => h x hx
      have hc := Subgroup.card_le_of_le hle
      rw [hS5_card, hg5_card] at hc
      omega
    let Z5S : Subgroup S5 := (Subgroup.zpowers g5Alt).comap S5.subtype
    have hcZ5S : Nat.card Z5S = 5 := by
      let e : Z5S ≃ Subgroup.zpowers g5Alt :=
        { toFun := fun g => ⟨g.1.1, g.2⟩
          invFun := fun g => ⟨⟨g.1, hg5_S5 g.2⟩, g.2⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      exact (Nat.card_congr e).trans hg5_card
    have hZ5S_idx : Z5S.index = 2 := by
      have hm := Subgroup.index_mul_card Z5S
      rw [hcZ5S, hS5_card] at hm; omega
    have hZ5S_norm : Z5S.Normal := Subgroup.normal_of_index_eq_two hZ5S_idx
    have hr_conj : r * g5Alt * r⁻¹ ∈ Subgroup.zpowers g5Alt := by
      have hrS : (⟨r, hrS5⟩ : S5) * ⟨g5Alt, hg5_S5 (Subgroup.mem_zpowers g5Alt)⟩ *
          (⟨r, hrS5⟩ : S5)⁻¹ ∈ Z5S :=
        hZ5S_norm.conj_mem _ (Subgroup.mem_zpowers g5Alt) ⟨r, hrS5⟩
      exact hrS
    obtain ⟨k_int, hk_int⟩ := Subgroup.mem_zpowers_iff.1 hr_conj
    let k : Fin 5 := ⟨k_int.natMod 5, Int.natMod_lt (by decide)⟩
    have hconj_k : r.1 * g5_6 * r.1⁻¹ = g5_6 ^ k.1 := by
      have hzp : (g5_6 ^ k_int) = g5_6 ^ k.1 := by
        have hpow5 : g5_6 ^ (5 : ℤ) = 1 := by exact_mod_cast g5_6_pow5
        have hdiv : 5 * (k_int / 5) + k_int % 5 = k_int := by omega
        calc g5_6 ^ k_int = g5_6 ^ (5 * (k_int / 5) + k_int % 5) := by rw [hdiv]
          _ = (g5_6 ^ (5 : ℤ)) ^ (k_int / 5) * g5_6 ^ (k_int % 5) := by rw [zpow_add, zpow_mul]
          _ = g5_6 ^ (k_int % 5) := by rw [hpow5, one_zpow, one_mul]
          _ = g5_6 ^ (k_int.natMod 5 : ℤ) := by
            congr 1; exact (Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))).symm
          _ = g5_6 ^ k.1 := zpow_natCast g5_6 k.1
      have hk_val := congrArg Subtype.val hk_int
      have hzval : (g5Alt ^ k_int).1 = g5_6 ^ k_int := rfl
      rw [hzval, hzp] at hk_val
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using hk_val.symm
    have hr5 : r.1 5 = 5 := hrS5.2
    have hr0_ne5 : r.1 0 ≠ 5 := fun h => by
      have : (0 : Fin 6) = 5 := r.1.injective (h.trans hr5.symm)
      revert this; decide
    have hr0_lt5 : (r.1 0).1 < 5 := by omega
    let sh : ℕ := (5 - (r.1 0).1) % 5
    let r' : alternatingGroup (Fin 6) := g5Alt ^ sh * r
    have hr'_S5 : r' ∈ S5 := S5.mul_mem (hg5_S5 ((Subgroup.zpowers g5Alt).pow_mem (Subgroup.mem_zpowers g5Alt) sh)) hrS5
    have hr'_notin : r' ∉ Subgroup.zpowers g5Alt := fun h => by
      have : r = (g5Alt ^ sh)⁻¹ * r' := by
        show r = (g5Alt ^ sh)⁻¹ * (g5Alt ^ sh * r); group
      rw [this] at hr_notin
      exact hr_notin ((Subgroup.zpowers g5Alt).mul_mem
        ((Subgroup.zpowers g5Alt).inv_mem ((Subgroup.zpowers g5Alt).pow_mem (Subgroup.mem_zpowers g5Alt) sh)) h)
    have hr'_0 : r'.1 0 = 0 := by
      have hg5_act : ∀ j : ℕ, (g5_6 ^ j) 0 = ⟨j % 5, by omega⟩ := fun j => by
        have hmod : g5_6 ^ j = g5_6 ^ (j % 5) := by
          conv_lhs => rw [← Nat.div_add_mod j 5]
          rw [pow_add, pow_mul, g5_6_pow5, one_pow, one_mul]
        have hmod_vals : ∀ t : ℕ, ∀ ht : t < 5, (g5_6 ^ t) 0 = ⟨t, by omega⟩ := fun t ht => by
          rcases show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega with rfl | rfl | rfl | rfl | rfl <;> rfl
        rw [hmod, hmod_vals (j % 5) (Nat.mod_lt _ (by decide))]
      change (g5_6 ^ sh * r.1) 0 = 0
      rw [Perm.mul_apply]
      have har : r.1 0 = (g5_6 ^ (r.1 0).1) 0 := by
        rw [hg5_act]; apply Fin.ext; simp [Nat.mod_eq_of_lt hr0_lt5]
      rw [har, ← Perm.mul_apply, ← pow_add]
      have hsplit : sh + (r.1 0).1 = 5 * ((sh + (r.1 0).1) / 5) + (sh + (r.1 0).1) % 5 :=
        (Nat.div_add_mod _ 5).symm
      rw [hsplit, pow_add, pow_mul, g5_6_pow5, one_pow, one_mul]
      have hmod0 : (sh + (r.1 0).1) % 5 = 0 := by dsimp [sh]; omega
      rw [hmod0, pow_zero, Perm.one_apply]
    have hr'_5 : r'.1 5 = 5 := hr'_S5.2
    have hr'_conj : r'.1 * g5_6 * r'.1⁻¹ = g5_6 ^ k.1 := by
      have : r'.1 = g5_6 ^ sh * r.1 := rfl
      rw [this]
      calc (g5_6 ^ sh * r.1) * g5_6 * (g5_6 ^ sh * r.1)⁻¹
          = g5_6 ^ sh * (r.1 * g5_6 * r.1⁻¹) * (g5_6 ^ sh)⁻¹ := by group
        _ = g5_6 ^ sh * g5_6 ^ k.1 * (g5_6 ^ sh)⁻¹ := by rw [hconj_k]
        _ = g5_6 ^ k.1 := by rw [← pow_add, add_comm sh k.1, pow_add, mul_assoc, mul_inv_cancel, mul_one]
    have hr'_mul : r'.1 * g5_6 = g5_6 ^ k.1 * r'.1 := by
      rw [← hr'_conj]; group
    have hr'_vals : ∀ i : ℕ, ∀ hi : i < 5, r'.1 ⟨i, by omega⟩ = (g5_6 ^ (k.1 * i)) 0 := fun i hi => by
      induction i with
      | zero => simpa using hr'_0
      | succ i ih =>
        have hi5 : i < 5 := by omega
        have hstep : g5_6 ⟨i, by omega⟩ = ⟨i + 1, by omega⟩ := by
          rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega with rfl | rfl | rfl | rfl <;> rfl
        have h1 := congrArg (fun p : Perm (Fin 6) => p ⟨i, by omega⟩) hr'_mul
        simp only [Perm.mul_apply, hstep] at h1
        rw [ih hi5, ← Perm.mul_apply, ← pow_add, show k.1 + k.1 * i = k.1 * (i + 1) from by ring] at h1
        exact h1
    have hr0_S5 : ⟨r0_6, r0_6_mem_alt⟩ ∈ S5 := by
      have hk_cases : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 ∨ k.1 = 4 := by omega
      rcases hk_cases with hk0 | hk1 | hk2 | hk3 | hk4
      · exfalso
        have h1 := hr'_vals 1 (by decide)
        rw [hk0, zero_mul, pow_zero, Perm.one_apply, ← hr'_0] at h1
        have hne : (1 : Fin 6) = 0 := r'.1.injective h1
        exact absurd hne (by decide)
      · exfalso
        have hv1 := hr'_vals 1 (by decide); rw [hk1] at hv1
        have hv2 := hr'_vals 2 (by decide); rw [hk1] at hv2
        have hv3 := hr'_vals 3 (by decide); rw [hk1] at hv3
        have hv4 := hr'_vals 4 (by decide); rw [hk1] at hv4
        have hr'_id : r' = 1 := Subtype.ext (Equiv.Perm.ext fun x => by
          fin_cases x
          · exact hr'_0
          · exact hv1.trans rfl
          · exact hv2.trans rfl
          · exact hv3.trans rfl
          · exact hv4.trans rfl
          · exact hr'_5)
        exact hr'_notin (hr'_id ▸ Subgroup.one_mem _)
      · exfalso
        have hr'_t : r'.1 = tPGL_6 := Equiv.Perm.ext fun x => by
          have hv1 := hr'_vals 1 (by decide); rw [hk2] at hv1
          have hv2 := hr'_vals 2 (by decide); rw [hk2] at hv2
          have hv3 := hr'_vals 3 (by decide); rw [hk2] at hv3
          have hv4 := hr'_vals 4 (by decide); rw [hk2] at hv4
          fin_cases x
          · exact hr'_0
          · exact hv1.trans rfl
          · exact hv2.trans rfl
          · exact hv3.trans rfl
          · exact hv4.trans rfl
          · exact hr'_5
        have hs := Equiv.Perm.mem_alternatingGroup.1 r'.2
        rw [hr'_t, tPGL_6_sign] at hs
        revert hs; decide
      · exfalso
        have hr'_t : r'.1 = tPGL_6⁻¹ := Equiv.Perm.ext fun x => by
          have hv1 := hr'_vals 1 (by decide); rw [hk3] at hv1
          have hv2 := hr'_vals 2 (by decide); rw [hk3] at hv2
          have hv3 := hr'_vals 3 (by decide); rw [hk3] at hv3
          have hv4 := hr'_vals 4 (by decide); rw [hk3] at hv4
          fin_cases x
          · exact hr'_0
          · exact hv1.trans rfl
          · exact hv2.trans rfl
          · exact hv3.trans rfl
          · exact hv4.trans rfl
          · exact hr'_5
        have hs := Equiv.Perm.mem_alternatingGroup.1 r'.2
        rw [hr'_t, map_inv, tPGL_6_sign] at hs
        revert hs; decide
      · have hr'_r0 : r'.1 = r0_6 := Equiv.Perm.ext fun x => by
          have hv1 := hr'_vals 1 (by decide); rw [hk4] at hv1
          have hv2 := hr'_vals 2 (by decide); rw [hk4] at hv2
          have hv3 := hr'_vals 3 (by decide); rw [hk4] at hv3
          have hv4 := hr'_vals 4 (by decide); rw [hk4] at hv4
          fin_cases x
          · exact hr'_0
          · exact hv1.trans rfl
          · exact hv2.trans rfl
          · exact hv3.trans rfl
          · exact hv4.trans rfl
          · exact hr'_5
        exact (Subtype.ext hr'_r0 : r' = ⟨r0_6, r0_6_mem_alt⟩) ▸ hr'_S5
    let r0Alt : alternatingGroup (Fin 6) := ⟨r0_6, r0_6_mem_alt⟩
    have hS5_eq : ∀ g : alternatingGroup (Fin 6), g ∈ S5 →
        ∃ b : Fin 2, ∃ k' : Fin 5, g.1 = s5El b k' := by
      let fS5 : Fin 2 × Fin 5 → S5 := fun ⟨b, k'⟩ =>
        ⟨⟨s5El b k', psl25Perm_le_alt (s5El_mem_psl25Perm b k')⟩,
          by
            refine ⟨?_, s5El_apply_five b k'⟩
            have hs5_eq : s5El b k' = if b.1 = 0 then g5_6 ^ k'.1 else r0_6 * g5_6 ^ k'.1 := by
              fin_cases b <;> fin_cases k' <;> decide
            have hA : (⟨s5El b k', psl25Perm_le_alt (s5El_mem_psl25Perm b k')⟩ :
                alternatingGroup (Fin 6)) ∈ H' := by
              split_ifs at hs5_eq with hb0
              · exact (Subtype.ext hs5_eq :
                  (⟨s5El b k', _⟩ : alternatingGroup (Fin 6)) = g5Alt ^ k'.1) ▸ H'.pow_mem hg5_in _
              · exact (Subtype.ext hs5_eq :
                  (⟨s5El b k', _⟩ : alternatingGroup (Fin 6)) = r0Alt * g5Alt ^ k'.1) ▸
                  H'.mul_mem hr0_S5.1 (H'.pow_mem hg5_in _)
            exact hA⟩
      have hfS5_inj : Function.Injective fS5 := fun x y h =>
        s5El_inj (congrArg (fun z : S5 => z.1.1) h)
      have hcardEq : Fintype.card (Fin 2 × Fin 5) = Nat.card S5 := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hS5_card]
      let : Fintype S5 := Fintype.ofFinite S5
      have hfS5_surj : Function.Surjective fS5 :=
        ((Fintype.bijective_iff_injective_and_card fS5).2
          ⟨hfS5_inj, by rw [Nat.card_eq_fintype_card] at hcardEq; exact hcardEq⟩).2
      intro g hg
      obtain ⟨⟨b, k'⟩, hk⟩ := hfS5_surj ⟨g, hg⟩
      exact ⟨b, k', (congrArg (fun z : S5 => z.1.1) hk).symm⟩
    have horb0 : (0 : Fin 6) ∈ finOrb H' 5 := by
      have hc6 : (finOrb H' 5).card = Fintype.card (Fin 6) :=
        (hH'_trans 5).trans (Fintype.card_fin 6).symm
      have heq := Finset.eq_univ_of_card _ hc6
      rw [heq]; exact Finset.mem_univ _
    obtain ⟨u, huH, hu50⟩ := (Finset.mem_filter.1 horb0).2
    obtain ⟨a₀, ha₀5⟩ := u.1.surjective (5 : Fin 6)
    have ha₀_ne5 : a₀ ≠ 5 := fun h => by
      have : (5 : Fin 6) = 0 := ha₀5.symm.trans (h ▸ hu50)
      revert this; decide
    have ha₀_lt5 : a₀.1 < 5 := by omega
    let w : alternatingGroup (Fin 6) := u * g5Alt ^ a₀.1
    have hw_H : w ∈ H' := H'.mul_mem huH (H'.pow_mem hg5_in _)
    have hw5 : w.1 5 = 0 := by
      change (u.1 * g5_6 ^ a₀.1) 5 = 0
      rw [Perm.mul_apply]
      have hg55 : ∀ j : ℕ, (g5_6 ^ j) 5 = 5 := fun j => by
        induction j with
        | zero => rfl
        | succ j ih => rw [pow_succ', Perm.mul_apply, ih]; rfl
      rw [hg55, hu50]
    have hw0 : w.1 0 = 5 := by
      change (u.1 * g5_6 ^ a₀.1) 0 = 5
      rw [Perm.mul_apply]
      have hg50 : ∀ j : ℕ, ∀ hj : j < 5, (g5_6 ^ j) 0 = ⟨j, by omega⟩ := fun j hj => by
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [pow_succ', Perm.mul_apply, ih (by omega)]
          rcases show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega with rfl | rfl | rfl | rfl <;> rfl
      rw [hg50 a₀.1 ha₀_lt5, Fin.eta, ha₀5]
    let uConj : alternatingGroup (Fin 6) := w * r0Alt * w⁻¹
    have huConj_5 : uConj.1 5 = 5 := by
      change (w.1 * r0_6 * w.1⁻¹) 5 = 5
      rw [Perm.mul_apply, Perm.mul_apply]
      have hwi5 : w.1⁻¹ 5 = 0 := w.1.injective (by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hw0])
      rw [hwi5]; change w.1 (r0_6 0) = 5; rw [show r0_6 0 = 0 from rfl, hw0]
    have huConj_0 : uConj.1 0 = 0 := by
      change (w.1 * r0_6 * w.1⁻¹) 0 = 0
      rw [Perm.mul_apply, Perm.mul_apply]
      have hwi0 : w.1⁻¹ 0 = 5 := w.1.injective (by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hw5])
      rw [hwi0]; change w.1 (r0_6 5) = 0; rw [show r0_6 5 = 5 from rfl, hw5]
    have huConj_ne1 : uConj ≠ 1 := fun h1 => by
      have : r0Alt = 1 := by
        have := congrArg (fun g => w⁻¹ * g * w) h1
        simpa [uConj, mul_assoc] using this
      have := congrArg (fun g : alternatingGroup (Fin 6) => g.1 1) this
      revert this; decide
    obtain ⟨bc, kc, huc_eq⟩ := hS5_eq uConj ⟨H'.mul_mem (H'.mul_mem hw_H hr0_S5.1) (H'.inv_mem hw_H), huConj_5⟩
    have huConj_r0 : uConj.1 = r0_6 := by
      fin_cases bc <;> fin_cases kc <;>
        first
        | (exfalso; have := huConj_0; rw [huc_eq] at this; revert this; decide)
        | (exfalso; apply huConj_ne1; apply Subtype.ext; exact huc_eq)
        | exact huc_eq
    have hw_comm : ∀ x : Fin 6, w.1 (r0_6 x) = r0_6 (w.1 x) := fun x => by
      have h := congrArg (fun p : Perm (Fin 6) => p (w.1 x)) huConj_r0
      change (w.1 * r0_6 * w.1⁻¹) (w.1 x) = r0_6 (w.1 x) at h
      rwa [Perm.mul_apply, Perm.mul_apply, ← Perm.mul_apply w.1⁻¹ w.1 x, inv_mul_cancel, Perm.one_apply] at h
    have hw4 : w.1 4 = r0_6 (w.1 1) := by simpa [show r0_6 1 = 4 from rfl] using hw_comm 1
    have hw3 : w.1 3 = r0_6 (w.1 2) := by simpa [show r0_6 2 = 3 from rfl] using hw_comm 2
    have finish_psl : w0_6 ∈ H'.map (Subgroup.subtype _) → ∃ g : alternatingGroup (Fin 6),
        H.map (MulAut.conj g).toMonoidHom = psl25Alt := fun hw0_mem => by
      have hw0A : ⟨w0_6, w0_6_mem_alt⟩ ∈ H' := by
        obtain ⟨k, hk, hkv⟩ := hw0_mem
        exact (Subtype.ext hkv : k = ⟨w0_6, w0_6_mem_alt⟩) ▸ hk
      have hpsl_le : psl25Alt ≤ H' := fun g hg => by
        have hg' : g.1 ∈ psl25Perm := hg
        have hmem : ∀ p ∈ psl25Perm, ∀ hp : p ∈ alternatingGroup (Fin 6),
            (⟨p, hp⟩ : alternatingGroup (Fin 6)) ∈ H' := by
          intro p hp
          induction hp using Subgroup.closure_induction with
          | mem s hs =>
            intro hpa
            rcases hs with rfl | rfl | rfl
            · exact hg5_in
            · exact hr0_S5.1
            · exact hw0A
          | one => intro _; exact H'.one_mem
          | mul a b ha hb iha ihb =>
            intro _; exact H'.mul_mem (iha (psl25Perm_le_alt ha)) (ihb (psl25Perm_le_alt hb))
          | inv a ha ih =>
            intro _; exact H'.inv_mem (ih (psl25Perm_le_alt ha))
        exact hmem g.1 hg' g.2
      refine ⟨gτ⁻¹, (Subgroup.eq_of_le_of_card_ge hpsl_le ?_).symm⟩
      rw [hH'_card, card_psl25Alt]
    have contra_wBad : (w.1 = wBad_6 ∨ w.1 = r0_6 * wBad_6) → False := fun hw_bad => by
      have hwBad_H : (⟨wBad_6, wBad_6_mem_alt⟩ : alternatingGroup (Fin 6)) ∈ H' := by
        rcases hw_bad with h1 | h2
        · exact (Subtype.ext h1.symm : (⟨wBad_6, wBad_6_mem_alt⟩ : alternatingGroup (Fin 6)) = w) ▸ hw_H
        · have : (⟨wBad_6, wBad_6_mem_alt⟩ : alternatingGroup (Fin 6)) = r0Alt⁻¹ * w :=
            Subtype.ext (by rw [Subgroup.coe_mul, Subgroup.coe_inv, h2, ← mul_assoc, r0_6_inv, r0_6_sq, one_mul])
          rw [this]; exact H'.mul_mem (H'.inv_mem hr0_S5.1) hw_H
      let wBadAlt : alternatingGroup (Fin 6) := ⟨wBad_6, wBad_6_mem_alt⟩
      let uBad : alternatingGroup (Fin 6) := (wBadAlt * g5Alt) ^ 2 * g5Alt * wBadAlt
      have huBad_H : uBad ∈ H' := H'.mul_mem (H'.mul_mem (H'.pow_mem (H'.mul_mem hwBad_H hg5_in) 2) hg5_in) hwBad_H
      have huBad_5 : uBad.1 5 = 5 := by decide
      obtain ⟨bb, kb, huBad_eq⟩ := hS5_eq uBad ⟨huBad_H, huBad_5⟩
      have h0 : uBad.1 0 = 2 := by decide
      have h2 : uBad.1 2 = 1 := by decide
      rw [huBad_eq] at h0 h2
      fin_cases bb <;> fin_cases kb <;> (revert h0 h2; decide)
    obtain ⟨y1, hy1⟩ : ∃ y1, w.1 1 = y1 := ⟨w.1 1, rfl⟩
    obtain ⟨y2, hy2⟩ : ∃ y2, w.1 2 = y2 := ⟨w.1 2, rfl⟩
    have solve_w : ∀ p : Perm (Fin 6),
        p 0 = 5 → p 1 = y1 → p 2 = y2 → p 3 = r0_6 y2 → p 4 = r0_6 y1 → p 5 = 0 →
        w.1 = p := fun p h0 h1' h2' h3' h4' h5' => Equiv.Perm.ext fun x => by
      fin_cases x
      · exact hw0.trans h0.symm
      · exact hy1.trans h1'.symm
      · exact hy2.trans h2'.symm
      · exact (hw3.trans (congrArg r0_6 hy2)).trans h3'.symm
      · exact (hw4.trans (congrArg r0_6 hy1)).trans h4'.symm
      · exact hw5.trans h5'.symm
    fin_cases y1 <;> fin_cases y2 <;>
      first
      | exact absurd (w.1.injective (hy1.trans hw5.symm)) (by decide)
      | exact absurd (w.1.injective (hy1.trans hw0.symm)) (by decide)
      | exact absurd (w.1.injective (hy2.trans hw5.symm)) (by decide)
      | exact absurd (w.1.injective (hy2.trans hw0.symm)) (by decide)
      | exact absurd (w.1.injective (hy1.trans hy2.symm)) (by decide)
      | exact absurd (w.1.injective (hy2.trans (by rw [hw4, hy1]; rfl))) (by decide)
      | (exfalso
         have hweq := solve_w (Equiv.swap 0 5) (by decide) (by decide) (by decide)
           (by decide) (by decide) (by decide)
         have hs := Equiv.Perm.mem_alternatingGroup.1 w.2
         rw [hweq, fin6_odd_case1] at hs; revert hs; decide)
      | (have hweq := solve_w (r0_6 * w0_6) (by decide) (by decide) (by decide)
           (by decide) (by decide) (by decide)
         have hw0_H : (⟨w0_6, w0_6_mem_alt⟩ : alternatingGroup (Fin 6)) ∈ H' := by
           have : (⟨w0_6, w0_6_mem_alt⟩ : alternatingGroup (Fin 6)) = r0Alt⁻¹ * w :=
             Subtype.ext (by rw [Subgroup.coe_mul, Subgroup.coe_inv, hweq, ← mul_assoc, r0_6_inv, r0_6_sq, one_mul])
           rw [this]; exact H'.mul_mem (H'.inv_mem hr0_S5.1) hw_H
         exact Or.inr (finish_psl ⟨_, hw0_H, rfl⟩))
      | (exfalso
         have hweq := solve_w (Equiv.swap 0 5 * Equiv.swap 1 2 * Equiv.swap 3 4)
           (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
         have hs := Equiv.Perm.mem_alternatingGroup.1 w.2
         rw [hweq, fin6_odd_case3] at hs; revert hs; decide)
      | (exfalso
         have hweq := solve_w wBad_6 (by decide) (by decide) (by decide)
           (by decide) (by decide) (by decide)
         exact contra_wBad (Or.inl hweq))
      | (exfalso
         have hweq := solve_w (r0_6 * wBad_6) (by decide) (by decide) (by decide)
           (by decide) (by decide) (by decide)
         exact contra_wBad (Or.inr hweq))
      | (exfalso
         have hweq := solve_w (Equiv.swap 0 5 * Equiv.swap 1 3 * Equiv.swap 2 4)
           (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
         have hs := Equiv.Perm.mem_alternatingGroup.1 w.2
         rw [hweq, fin6_odd_case4] at hs; revert hs; decide)
      | (have hweq := solve_w w0_6 (by decide) (by decide) (by decide)
           (by decide) (by decide) (by decide)
         exact Or.inr (finish_psl ⟨w, hw_H, hweq⟩))
      | (exfalso
         have hweq := solve_w (Equiv.swap 2 3 * w0_6) (by decide) (by decide) (by decide)
           (by decide) (by decide) (by decide)
         have hs := Equiv.Perm.mem_alternatingGroup.1 w.2
         rw [hweq, fin6_odd_case2] at hs; revert hs; decide)
  · push Not at htrans
    by_cases hfix : ∃ x₀ : Fin 6, (finOrb H x₀).card = 1
    · obtain ⟨x₀, hx0⟩ := hfix
      have hsub : H ≤ altPointStab 6 x₀ := fun g hg => by
        have hg_in : g.1 x₀ ∈ finOrb H x₀ := Finset.mem_filter.2 ⟨Finset.mem_univ _, g, hg, rfl⟩
        obtain ⟨y, hy⟩ := Finset.card_eq_one.1 hx0
        have hx_eq : x₀ = y := Finset.mem_singleton.1 (hy ▸ horb_mem H x₀)
        have hg_eq : g.1 x₀ = y := Finset.mem_singleton.1 (hy ▸ hg_in)
        exact hg_eq.trans hx_eq.symm
      have hcardS : Nat.card (altPointStab 6 x₀) = 60 := by
        have h := Subgroup.index_mul_card (altPointStab 6 x₀)
        rw [card_altPointStab (by decide) x₀, hcardA6] at h
        omega
      exact Or.inl ⟨x₀, Subgroup.eq_of_le_of_card_ge hsub (by omega)⟩
    · exfalso
      push Not at hfix
      obtain ⟨x, hx_ne⟩ := htrans
      let O : Finset (Fin 6) := finOrb H x
      have hO_pos : 1 ≤ O.card := Finset.card_pos.2 ⟨x, horb_mem H x⟩
      have hO_le : O.card ≤ 6 := (Finset.card_le_univ _).trans (by simp [Fintype.card_fin])
      have hO_ne6 : O.card ≠ 6 := hx_ne
      have hO_lt : O.card < 6 := by omega
      have hO_ne1 : O.card ≠ 1 := hfix x
      have hO_ne5 : O.card ≠ 5 := fun h5 => by
        have hc1 : (Finset.univ \ O).card = 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, h5]
        obtain ⟨y, hy⟩ := Finset.card_eq_one.1 hc1
        have hy_not : y ∉ O := (Finset.mem_sdiff.1 (hy ▸ Finset.mem_singleton_self y)).2
        have horb_y1 : (finOrb H y).card = 1 := by
          apply Finset.card_eq_one.2
          refine ⟨y, Finset.eq_singleton_iff_unique_mem.2 ⟨horb_mem H y, fun z hz => ?_⟩⟩
          obtain ⟨g, hg, rfl⟩ := (Finset.mem_filter.1 hz).2
          have hgin : g.1 y ∈ Finset.univ \ O := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hm => by
            have := horb_inv H x g⁻¹ (H.inv_mem hg) (g.1 y) hm
            have hfix_y : g.1⁻¹ (g.1 y) = y := g.1.injective (by simp)
            exact hy_not (hfix_y ▸ this)⟩
          exact Finset.mem_singleton.1 (hy ▸ hgin)
        exact hfix y horb_y1
      have hO_range : O.card = 2 ∨ O.card = 3 ∨ O.card = 4 := by omega
      let Oc : Finset (Fin 6) := Finset.univ \ O
      have hOc_inv : ∀ g ∈ H, ∀ z ∈ Oc, g.1 z ∈ Oc := fun g hg z hz => by
        rw [Finset.mem_sdiff] at hz ⊢
        refine ⟨Finset.mem_univ _, fun hm => hz.2 ?_⟩
        have := horb_inv H x g⁻¹ (H.inv_mem hg) (g.1 z) hm
        simpa using this
      let toPair : H → Perm O × Perm Oc := fun g =>
        ( { toFun := fun z => ⟨g.1.1 z.1, horb_inv H x g.1 g.2 z.1 z.2⟩
            invFun := fun z => ⟨g.1.1⁻¹ z.1, horb_inv H x g.1⁻¹ (H.inv_mem g.2) z.1 z.2⟩
            left_inv := fun ⟨_, _⟩ => Subtype.ext (by simp)
            right_inv := fun ⟨_, _⟩ => Subtype.ext (by simp) },
          { toFun := fun z => ⟨g.1.1 z.1, hOc_inv g.1 g.2 z.1 z.2⟩
            invFun := fun z => ⟨g.1.1⁻¹ z.1, hOc_inv g.1⁻¹ (H.inv_mem g.2) z.1 z.2⟩
            left_inv := fun ⟨_, _⟩ => Subtype.ext (by simp)
            right_inv := fun ⟨_, _⟩ => Subtype.ext (by simp) } )
      have htoPair_inj : Function.Injective toPair := fun g₁ g₂ h => by
        apply Subtype.ext; apply Subtype.ext; apply Equiv.Perm.ext; intro z
        by_cases hz : z ∈ O
        · exact congrArg (fun p : Perm O × Perm Oc => (p.1 ⟨z, hz⟩).1) h
        · have hzc : z ∈ Oc := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hz⟩
          exact congrArg (fun p : Perm O × Perm Oc => (p.2 ⟨z, hzc⟩).1) h
      have hle := Nat.card_le_card_of_injective toPair htoPair_inj
      have hcardProd : Nat.card (Perm O × Perm Oc) = O.card.factorial * Oc.card.factorial := by
        rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_coe,
          Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_coe]
      have hOc_card : Oc.card = 6 - O.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      rw [hcardH, hcardProd, hOc_card] at hle
      rcases hO_range with h2 | h3 | h4
      · rw [h2] at hle; revert hle; decide
      · rw [h3] at hle; revert hle; decide
      · rw [h4] at hle; revert hle; decide

end IndexSixAlt

/-! ## 4. General `5 ≤ m` Classification in Giants `G` (`A_m ≤ G ≤ S_m`) -/

section GeneralClassification

/-- Point stabilizer `{g : Perm (Fin m) | g x₀ = x₀}` as a subgroup of `Perm (Fin m)`. -/
def permPointStab (m : ℕ) (x₀ : Fin m) : Subgroup (Perm (Fin m)) where
  carrier := { g | g x₀ = x₀ }
  one_mem' := rfl
  mul_mem' := fun {g h} hg hh => by change (g * h) x₀ = x₀; rw [Perm.mul_apply, hh, hg]
  inv_mem' := fun {g} hg => by
    change g⁻¹ x₀ = x₀
    exact g.injective (by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hg])

lemma card_permPointStab {m : ℕ} (_hm : 1 ≤ m) (x₀ : Fin m) :
    (permPointStab m x₀).index = m := by
  let f : Perm (Fin m) ⧸ permPointStab m x₀ → Fin m :=
    Quotient.lift (fun g : Perm (Fin m) => g x₀) fun g₁ g₂ hr => by
      replace hr : g₁⁻¹ * g₂ ∈ permPointStab m x₀ := QuotientGroup.leftRel_apply.1 hr
      have hmem : (g₁⁻¹ * g₂) x₀ = x₀ := hr
      rw [Perm.mul_apply] at hmem
      have h1 := congrArg g₁ hmem
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at h1
      exact h1.symm
  have hf_bij : Function.Bijective f := by
    refine ⟨fun q₁ q₂ h => ?_, fun y => ?_⟩
    · induction q₁ using Quotient.inductionOn' with | _ g₁ =>
      induction q₂ using Quotient.inductionOn' with | _ g₂ =>
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply]
      change (g₁⁻¹ * g₂) x₀ = x₀
      rw [Perm.mul_apply]
      exact g₁.injective (by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]; exact h.symm)
    · exact ⟨Quotient.mk'' (Equiv.swap x₀ y), Equiv.swap_apply_left x₀ y⟩
  have hc := Nat.card_congr (Equiv.ofBijective f hf_bij)
  have hFin : Nat.card (Fin m) = m := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  exact hc.trans hFin

lemma altPointStab_eq_comap_permPointStab {m : ℕ} (x₀ : Fin m) :
    altPointStab m x₀ = (permPointStab m x₀).comap (alternatingGroup (Fin m)).subtype :=
  Subgroup.ext fun _ => Iff.rfl

lemma normalizer_altPointStab_eq_permPointStab {m : ℕ} (hm : 4 ≤ m) (x₀ : Fin m) :
    ∀ σ : Perm (Fin m), (∀ a ∈ altPointStab m x₀, σ * a.1 * σ⁻¹ ∈ permPointStab m x₀) →
      σ x₀ = x₀ := by
  intro σ hnorm
  by_contra hx0
  let y : Fin m := σ⁻¹ x₀
  have hσy : σ y = x₀ := by
    change σ (σ⁻¹ x₀) = x₀
    rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
  have hy_ne : y ≠ x₀ := fun h => hx0 (h ▸ hσy)
  let S : Finset (Fin m) := Finset.univ.filter (fun w => w ≠ x₀ ∧ w ≠ y)
  have hS_eq : S = Finset.univ \ ({x₀, y} : Finset (Fin m)) := by
    ext w; simp [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  have hS_card : 2 ≤ S.card := by
    rw [hS_eq]
    have hd := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin m)) {x₀, y}
    have hi : (Finset.univ ∩ ({x₀, y} : Finset (Fin m))).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin] at hd
    omega
  obtain ⟨u, huS, v, hvS, huv⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
  have hux : u ≠ x₀ := (Finset.mem_filter.1 huS).2.1
  have huy : u ≠ y := (Finset.mem_filter.1 huS).2.2
  have hvx : v ≠ x₀ := (Finset.mem_filter.1 hvS).2.1
  have hvy : v ≠ y := (Finset.mem_filter.1 hvS).2.2
  let c : alternatingGroup (Fin m) := ⟨cyc3 y u v, cyc3_mem_alt huy.symm hvy.symm⟩
  have hc_mem : c ∈ altPointStab m x₀ := cyc3_other hy_ne.symm hux.symm hvx.symm
  have hfix := hnorm c hc_mem
  have hconj : σ * c.1 * σ⁻¹ = cyc3 x₀ (σ u) (σ v) := by rw [cyc3_conj, hσy]
  change (σ * c.1 * σ⁻¹) x₀ = x₀ at hfix
  rw [hconj, cyc3_fst (fun h => huy (σ.injective (h.symm.trans hσy.symm)))
    (fun h => hvy (σ.injective (h.symm.trans hσy.symm))) (fun h => huv (σ.injective h))] at hfix
  exact huy (σ.injective (hfix.trans hσy.symm))

theorem alt_le_subgroup_cases {m : ℕ} (hm : 2 ≤ m) {G : Subgroup (Perm (Fin m))}
    (hAG : alternatingGroup (Fin m) ≤ G) :
    G = alternatingGroup (Fin m) ∨ G = ⊤ := by
  have hidxA : (alternatingGroup (Fin m)).index = 2 := by
    have hcA := card_alt_eq_half_fact (m := m) hm
    have hP : Nat.card (Perm (Fin m)) = m.factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    have hm' := Subgroup.index_mul_card (alternatingGroup (Fin m))
    rw [hP] at hm'
    have hpos : 0 < Nat.card (alternatingGroup (Fin m)) := Nat.card_pos
    nlinarith
  have hm_mul := Subgroup.relIndex_mul_index hAG
  rw [hidxA] at hm_mul
  have hpos : 0 < G.index := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hm_mul; omega)
  have hd : G.index = 1 ∨ G.index = 2 := by
    have hle : G.index ≤ 2 :=
      Nat.le_of_dvd (by decide) ⟨(alternatingGroup (Fin m)).relIndex G, by linarith⟩
    omega
  rcases hd with h1 | h2
  · exact Or.inr (Subgroup.index_eq_one.1 h1)
  · exact Or.inl (Subgroup.eq_of_le_of_card_ge hAG (by
      have hm1 := Subgroup.index_mul_card G
      have hm2 := Subgroup.index_mul_card (alternatingGroup (Fin m))
      rw [h2] at hm1; rw [hidxA] at hm2
      omega)).symm

lemma permPointStab_conj_alt {m : ℕ} (hm : 3 ≤ m) (x₀ : Fin m) :
    ∃ g ∈ alternatingGroup (Fin m),
      (permPointStab m x₀).map (MulAut.conj g).toMonoidHom = permPointStab m ⟨0, by omega⟩ := by
  obtain ⟨g, hgA, hgx⟩ := alt_trans_pair hm x₀ ⟨0, by omega⟩
  refine ⟨g, hgA, Subgroup.ext fun h => ?_⟩
  simp only [Subgroup.mem_map]
  have hginv0 : g⁻¹ ⟨0, by omega⟩ = x₀ := g.injective (by
    rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hgx])
  constructor
  · rintro ⟨k, hk, rfl⟩
    change (g * k * g⁻¹) ⟨0, by omega⟩ = ⟨0, by omega⟩
    rw [Perm.mul_apply, Perm.mul_apply, hginv0, hk, hgx]
  · intro hh
    refine ⟨g⁻¹ * h * g, ?_, by change g * (g⁻¹ * h * g) * g⁻¹ = h; group⟩
    change (g⁻¹ * h * g) x₀ = x₀
    rw [Perm.mul_apply, Perm.mul_apply, hgx, hh, hginv0]

lemma giant_pointStab_conj {m : ℕ} (hm : 3 ≤ m) {G : Subgroup (Perm (Fin m))}
    (hAG : alternatingGroup (Fin m) ≤ G) (x₀ : Fin m) :
    ∃ g ∈ G, (G ⊓ permPointStab m x₀).map (MulAut.conj g).toMonoidHom =
      G ⊓ permPointStab m ⟨0, by omega⟩ := by
  obtain ⟨g, hgA, hconj⟩ := permPointStab_conj_alt hm x₀
  refine ⟨g, hAG hgA, Subgroup.ext fun h => ?_⟩
  simp only [Subgroup.mem_map, Subgroup.mem_inf]
  constructor
  · rintro ⟨k, ⟨hkG, hkS⟩, rfl⟩
    have hgG := hAG hgA
    have h1 : (MulAut.conj g).toMonoidHom k ∈ G :=
      G.mul_mem (G.mul_mem hgG hkG) (G.inv_mem hgG)
    have h2 : (MulAut.conj g).toMonoidHom k ∈ permPointStab m ⟨0, by omega⟩ := by
      rw [← hconj]; exact ⟨k, hkS, rfl⟩
    exact ⟨h1, h2⟩
  · rintro ⟨hhG, hhS⟩
    have hgG := hAG hgA
    have hkS : g⁻¹ * h * g ∈ permPointStab m x₀ := by
      rw [← hconj] at hhS
      obtain ⟨k, hk, hk_eq⟩ := hhS
      have : k = g⁻¹ * h * g := by
        change g * k * g⁻¹ = h at hk_eq
        calc k = g⁻¹ * (g * k * g⁻¹) * g := by group
          _ = g⁻¹ * h * g := by rw [hk_eq]
      exact this ▸ hk
    exact ⟨g⁻¹ * h * g, ⟨G.mul_mem (G.mul_mem (G.inv_mem hgG) hhG) hgG, hkS⟩,
      by change g * (g⁻¹ * h * g) * g⁻¹ = h; group⟩

private lemma relIndex_top_eq_index {G_t : Type*} [Group G_t] (U : Subgroup G_t) :
    U.relIndex ⊤ = U.index := by
  let f : (⊤ : Subgroup G_t) ⧸ U.subgroupOf ⊤ → G_t ⧸ U :=
    Quotient.lift (fun g : (⊤ : Subgroup G_t) => QuotientGroup.mk g.1) fun g₁ g₂ hr => by
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply]
      have hmem : g₁⁻¹ * g₂ ∈ U.subgroupOf ⊤ := QuotientGroup.leftRel_apply.1 hr
      exact hmem
  refine Nat.card_congr (Equiv.ofBijective f ⟨fun q₁ q₂ h => ?_, fun q => ?_⟩)
  · induction q₁ using Quotient.inductionOn' with | _ g₁ =>
    induction q₂ using Quotient.inductionOn' with | _ g₂ =>
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply]
    have hq : g₁.1⁻¹ * g₂.1 ∈ U := QuotientGroup.eq.1 h
    exact hq
  · induction q using Quotient.inductionOn' with | _ g =>
    exact ⟨Quotient.mk'' ⟨g, Subgroup.mem_top g⟩, rfl⟩

private lemma top_index_m_alt_comap {m : ℕ} (hm : 5 ≤ m)
    {U : Subgroup (Perm (Fin m))} (hidx : U.index = m) :
    let UA : Subgroup (alternatingGroup (Fin m)) := U.comap (alternatingGroup (Fin m)).subtype
    UA.index = m ∧ Nat.card UA * 2 = Nat.card U := by
  intro UA
  have hP : Nat.card (Perm (Fin m)) = m.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hcA := card_alt_eq_half_fact (m := m) (by omega)
  have hmU := Subgroup.index_mul_card U
  rw [hidx, hP] at hmU
  have hnot_le : ¬ (U ≤ alternatingGroup (Fin m)) := fun hUA => by
    have heq : Nat.card UA = Nat.card U := by
      let e : UA ≃ U :=
        { toFun := fun ⟨g, hg⟩ => ⟨g.1, hg⟩
          invFun := fun ⟨g, hg⟩ => ⟨⟨g, hUA hg⟩, hg⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      exact Nat.card_congr e
    have hne_top : UA ≠ ⊤ := fun htop => by
      have hc1 : Nat.card UA = Nat.card (alternatingGroup (Fin m)) := by
        rw [htop]; exact Nat.card_congr (Subgroup.topEquiv (G := alternatingGroup (Fin m))).toEquiv
      have hposU : 0 < Nat.card U := Nat.card_pos
      have hm2 : m = 2 := Nat.eq_of_mul_eq_mul_right hposU (by
        calc m * Nat.card U = m.factorial := hmU
          _ = 2 * Nat.card (alternatingGroup (Fin m)) := hcA.symm
          _ = 2 * Nat.card UA := by rw [hc1]
          _ = 2 * Nat.card U := by rw [heq] )
      omega
    have hge := alt_no_proper_sub_index_lt hm UA hne_top
    have hmUA := Subgroup.index_mul_card UA
    rw [heq] at hmUA
    have hle_prod := Nat.mul_le_mul_right (Nat.card U) hge
    rw [hmUA] at hle_prod
    have hposU : 0 < Nat.card U := Nat.card_pos
    have : m * Nat.card U = 2 * Nat.card (alternatingGroup (Fin m)) := by
      calc m * Nat.card U = m.factorial := hmU
        _ = 2 * Nat.card (alternatingGroup (Fin m)) := hcA.symm
    have : 2 * Nat.card (alternatingGroup (Fin m)) ≤ Nat.card (alternatingGroup (Fin m)) := by
      omega
    have hposA : 0 < Nat.card (alternatingGroup (Fin m)) := Nat.card_pos
    omega
  let U_alt : Subgroup U := (alternatingGroup (Fin m)).comap U.subtype
  have hUalt_ne : U_alt ≠ ⊤ := fun htop => hnot_le fun x hx =>
    have : (⟨x, hx⟩ : U) ∈ U_alt := htop ▸ Subgroup.mem_top _
    this
  have hUalt_idx_le2 : U_alt.index ≤ 2 := by
    let f : U ⧸ U_alt → Perm (Fin m) ⧸ alternatingGroup (Fin m) :=
      Quotient.lift (fun g : U => QuotientGroup.mk g.1) fun g₁ g₂ hr => by
        apply Quotient.sound'
        replace hr := QuotientGroup.leftRel_apply.1 hr
        rw [QuotientGroup.leftRel_apply]
        exact hr
    have hf_inj : Function.Injective f := fun q₁ q₂ h => by
      induction q₁ using Quotient.inductionOn' with | _ g₁ =>
      induction q₂ using Quotient.inductionOn' with | _ g₂ =>
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply]
      have hq : g₁.1⁻¹ * g₂.1 ∈ alternatingGroup (Fin m) := QuotientGroup.eq.1 h
      exact hq
    have hle := Nat.card_le_card_of_injective f hf_inj
    have hidxA : (alternatingGroup (Fin m)).index = 2 := by
      have hm' := Subgroup.index_mul_card (alternatingGroup (Fin m))
      rw [hP] at hm'
      have hpos : 0 < Nat.card (alternatingGroup (Fin m)) := Nat.card_pos
      nlinarith
    exact hle.trans hidxA.le
  have hUalt_idx_ne1 : U_alt.index ≠ 1 := fun h1 => hUalt_ne (Subgroup.index_eq_one.1 h1)
  have hUalt_idx : U_alt.index = 2 := by
    have : 0 < U_alt.index := Nat.pos_of_ne_zero fun h => by
      have := Subgroup.index_mul_card U_alt; rw [h, zero_mul] at this
      exact Nat.ne_of_gt Nat.card_pos this.symm
    omega
  have hc_Ualt : Nat.card U_alt = Nat.card UA := by
    let e : U_alt ≃ UA :=
      { toFun := fun g => ⟨⟨g.1.1, g.2⟩, g.1.2⟩
        invFun := fun g => ⟨⟨g.1.1, g.2⟩, g.1.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    exact Nat.card_congr e
  have hm_Ualt := Subgroup.index_mul_card U_alt
  rw [hUalt_idx, hc_Ualt] at hm_Ualt
  have hm_UA := Subgroup.index_mul_card UA
  have hposUA : 0 < Nat.card UA := Nat.card_pos
  have hUA_idx : UA.index = m := by
    refine Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * Nat.card UA) ?_
    calc UA.index * (2 * Nat.card UA) = 2 * (UA.index * Nat.card UA) := by ring
      _ = 2 * Nat.card (alternatingGroup (Fin m)) := by rw [hm_UA]
      _ = m.factorial := by rw [← hcA, mul_comm]
      _ = m * Nat.card U := hmU.symm
      _ = m * (2 * Nat.card UA) := by rw [hm_Ualt]
  exact ⟨hUA_idx, by omega⟩

theorem giant_index_m_sub_classified {m : ℕ} (hm : 5 ≤ m) (hm6 : m ≠ 6)
    {G U : Subgroup (Perm (Fin m))} (hAG : alternatingGroup (Fin m) ≤ G)
    (hUG : U ≤ G) (hidx : U.relIndex G = m) :
    ∃ x₀ : Fin m, U = G ⊓ permPointStab m x₀ := by
  rcases alt_le_subgroup_cases (by omega : 2 ≤ m) hAG with rfl | rfl
  · let UA : Subgroup (alternatingGroup (Fin m)) := U.comap (alternatingGroup (Fin m)).subtype
    have hUA_idx : UA.index = m := hidx
    obtain ⟨x₀, hx₀⟩ := alt_sub_index_m_pointStab hm hm6 UA hUA_idx
    refine ⟨x₀, Subgroup.ext fun g => ⟨fun hg => ⟨hUG hg, ?_⟩, fun ⟨hgA, hgS⟩ => ?_⟩⟩
    · have : (⟨g, hUG hg⟩ : alternatingGroup (Fin m)) ∈ UA := hg
      rw [hx₀, mem_altPointStab] at this
      exact this
    · have : (⟨g, hgA⟩ : alternatingGroup (Fin m)) ∈ altPointStab m x₀ := hgS
      rw [← hx₀] at this
      exact this
  · rw [relIndex_top_eq_index] at hidx
    obtain ⟨hUA_idx, _⟩ := top_index_m_alt_comap hm hidx
    let UA : Subgroup (alternatingGroup (Fin m)) := U.comap (alternatingGroup (Fin m)).subtype
    obtain ⟨x₀, hx₀⟩ := alt_sub_index_m_pointStab hm hm6 UA hUA_idx
    have hU_sub : U ≤ permPointStab m x₀ := fun u hu => by
      refine normalizer_altPointStab_eq_permPointStab (by omega : 4 ≤ m) x₀ u fun a ha => ?_
      rw [← hx₀] at ha
      have haU : a.1 ∈ U := ha
      have haA : a.1 ∈ alternatingGroup (Fin m) := a.2
      have hconjU : u * a.1 * u⁻¹ ∈ U := U.mul_mem (U.mul_mem hu haU) (U.inv_mem hu)
      have hconjA : u * a.1 * u⁻¹ ∈ alternatingGroup (Fin m) := by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv,
          Equiv.Perm.mem_alternatingGroup.1 haA]
        simp
      have : (⟨u * a.1 * u⁻¹, hconjA⟩ : alternatingGroup (Fin m)) ∈ UA := hconjU
      rw [hx₀, mem_altPointStab] at this
      exact this
    have hcard_eq : Nat.card (permPointStab m x₀) = Nat.card U := by
      have h1 := Subgroup.index_mul_card (permPointStab m x₀)
      have h2 := Subgroup.index_mul_card U
      rw [card_permPointStab (by omega : 1 ≤ m) x₀] at h1
      rw [hidx] at h2
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (h1.trans h2.symm)
    exact ⟨x₀, by rw [top_inf_eq]; exact Subgroup.eq_of_le_of_card_ge hU_sub hcard_eq.le⟩

private lemma nat_card_map_conj {G : Type*} [Group G] (H : Subgroup G) (σ : G) :
    Nat.card (H.map (MulAut.conj σ).toMonoidHom) = Nat.card H := by
  refine (Nat.card_congr (Equiv.ofBijective
    (fun x : H => (⟨(MulAut.conj σ).toMonoidHom x.1, x.1, x.2, rfl⟩ :
      H.map (MulAut.conj σ).toMonoidHom))
    ⟨fun x y h => Subtype.ext ((MulAut.conj σ).injective (congrArg Subtype.val h)),
     fun ⟨y, x, hx, hy⟩ => ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩)).symm

theorem giant_index_six_sub_classified
    {G U : Subgroup (Perm (Fin 6))} (hAG : alternatingGroup (Fin 6) ≤ G)
    (hUG : U ≤ G) (hidx : U.relIndex G = 6) :
    (∃ σ ∈ G, U.map (MulAut.conj σ).toMonoidHom = G ⊓ permPointStab 6 0) ∨
      ∃ σ ∈ G, U.map (MulAut.conj σ).toMonoidHom = G ⊓ pgl25Perm := by
  rcases alt_le_subgroup_cases (by decide : 2 ≤ 6) hAG with rfl | rfl
  · let UA : Subgroup (alternatingGroup (Fin 6)) := U.comap (alternatingGroup (Fin 6)).subtype
    have hUA_idx : UA.index = 6 := hidx
    rcases alt_index_six_sub_classified UA hUA_idx with ⟨x₀, hx₀⟩ | ⟨g, hg⟩
    · left
      have hU_eq : U = alternatingGroup (Fin 6) ⊓ permPointStab 6 x₀ :=
        Subgroup.ext fun σ => ⟨fun hσ => ⟨hUG hσ, by
          have : (⟨σ, hUG hσ⟩ : alternatingGroup (Fin 6)) ∈ UA := hσ
          rw [hx₀, mem_altPointStab] at this; exact this⟩,
          fun ⟨hσA, hσS⟩ => by
            have : (⟨σ, hσA⟩ : alternatingGroup (Fin 6)) ∈ altPointStab 6 x₀ := hσS
            rw [← hx₀] at this; exact this⟩
      obtain ⟨σ, hσA, hconj⟩ := giant_pointStab_conj (by decide : 3 ≤ 6) le_rfl x₀
      exact ⟨σ, hσA, hU_eq ▸ hconj⟩
    · right
      refine ⟨g.1, g.2, Subgroup.ext fun x => ?_⟩
      rw [inf_comm, pgl25Perm_inter_alt]
      simp only [Subgroup.mem_map]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hconjA : g.1 * u * g.1⁻¹ ∈ alternatingGroup (Fin 6) :=
          (alternatingGroup (Fin 6)).mul_mem ((alternatingGroup (Fin 6)).mul_mem g.2 (hUG hu))
            ((alternatingGroup (Fin 6)).inv_mem g.2)
        have hmem : (⟨g.1 * u * g.1⁻¹, hconjA⟩ : alternatingGroup (Fin 6)) ∈
            UA.map (MulAut.conj g).toMonoidHom :=
          ⟨⟨u, hUG hu⟩, hu, Subtype.ext rfl⟩
        rw [hg] at hmem
        exact hmem
      · intro hx
        have hmem : (⟨x, psl25Perm_le_alt hx⟩ : alternatingGroup (Fin 6)) ∈ psl25Alt := hx
        rw [← hg] at hmem
        obtain ⟨u, hu, hgu⟩ := hmem
        refine ⟨u.1, hu, ?_⟩
        change g.1 * u.1 * g.1⁻¹ = x
        exact congrArg Subtype.val hgu
  · rw [relIndex_top_eq_index] at hidx
    obtain ⟨hUA_idx, _⟩ := top_index_m_alt_comap (by decide : 5 ≤ 6) hidx
    let UA : Subgroup (alternatingGroup (Fin 6)) := U.comap (alternatingGroup (Fin 6)).subtype
    rcases alt_index_six_sub_classified UA hUA_idx with ⟨x₀, hx₀⟩ | ⟨g, hg⟩
    · left
      have hU_sub : U ≤ permPointStab 6 x₀ := fun u hu => by
        refine normalizer_altPointStab_eq_permPointStab (by decide : 4 ≤ 6) x₀ u fun a ha => ?_
        rw [← hx₀] at ha
        have hconjU : u * a.1 * u⁻¹ ∈ U := U.mul_mem (U.mul_mem hu ha) (U.inv_mem hu)
        have hconjA : u * a.1 * u⁻¹ ∈ alternatingGroup (Fin 6) := by
          rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv,
            Equiv.Perm.mem_alternatingGroup.1 a.2]; simp
        have : (⟨u * a.1 * u⁻¹, hconjA⟩ : alternatingGroup (Fin 6)) ∈ UA := hconjU
        rw [hx₀, mem_altPointStab] at this; exact this
      have hcard_eq : Nat.card (permPointStab 6 x₀) = Nat.card U := by
        have h1 := Subgroup.index_mul_card (permPointStab 6 x₀)
        have h2 := Subgroup.index_mul_card U
        rw [card_permPointStab (by decide : 1 ≤ 6) x₀] at h1
        rw [hidx] at h2
        omega
      have hU_eq : U = permPointStab 6 x₀ := Subgroup.eq_of_le_of_card_ge hU_sub hcard_eq.le
      obtain ⟨σ, _, hconj⟩ := permPointStab_conj_alt (by decide : 3 ≤ 6) x₀
      refine ⟨σ, Subgroup.mem_top _, ?_⟩
      rw [top_inf_eq, hU_eq]; exact hconj
    · right
      refine ⟨g.1, Subgroup.mem_top _, ?_⟩
      let U' := U.map (MulAut.conj g.1).toMonoidHom
      have hU'_norm : U' ≤ Subgroup.normalizer (psl25Perm : Set (Perm (Fin 6))) := by
        rintro u' ⟨u, hu, rfl⟩
        have hconj_UA : ∀ q : alternatingGroup (Fin 6), q ∈ UA ↔ (g.1 * q.1 * g.1⁻¹) ∈ psl25Perm :=
          fun q => by
            constructor
            · intro hq
              have : (MulAut.conj g).toMonoidHom q ∈ UA.map (MulAut.conj g).toMonoidHom := ⟨q, hq, rfl⟩
              rw [hg] at this; exact this
            · intro hp
              have hmem : (⟨g.1 * q.1 * g.1⁻¹, (alternatingGroup (Fin 6)).mul_mem
                ((alternatingGroup (Fin 6)).mul_mem g.2 q.2) ((alternatingGroup (Fin 6)).inv_mem g.2)⟩ :
                alternatingGroup (Fin 6)) ∈ psl25Alt := hp
              rw [← hg] at hmem
              obtain ⟨q', hq', hq'eq⟩ := hmem
              have : q' = q := Subtype.ext (by
                have hv := congrArg Subtype.val hq'eq
                change g.1 * q'.1 * g.1⁻¹ = g.1 * q.1 * g.1⁻¹ at hv
                calc q'.1 = g.1⁻¹ * (g.1 * q'.1 * g.1⁻¹) * g.1 := by group
                  _ = g.1⁻¹ * (g.1 * q.1 * g.1⁻¹) * g.1 := by rw [hv]
                  _ = q.1 := by group)
              exact this ▸ hq'
        have hconj_u : ∀ k ∈ U, ∀ q ∈ psl25Perm,
            (g.1 * k * g.1⁻¹) * q * (g.1 * k * g.1⁻¹)⁻¹ ∈ psl25Perm := fun k hk q hq => by
          have hqA : q ∈ alternatingGroup (Fin 6) := psl25Perm_le_alt hq
          let gqg : alternatingGroup (Fin 6) := ⟨g.1⁻¹ * q * g.1,
            (alternatingGroup (Fin 6)).mul_mem
              ((alternatingGroup (Fin 6)).mul_mem ((alternatingGroup (Fin 6)).inv_mem g.2) hqA) g.2⟩
          have hgq : gqg ∈ UA := by
            rw [hconj_UA gqg]
            have heq : g.1 * (g.1⁻¹ * q * g.1) * g.1⁻¹ = q := by group
            exact heq.symm ▸ hq
          have hku : k * gqg.1 * k⁻¹ ∈ U := U.mul_mem (U.mul_mem hk hgq) (U.inv_mem hk)
          have hkuA : k * (g.1⁻¹ * q * g.1) * k⁻¹ ∈ alternatingGroup (Fin 6) := by
            rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv, map_mul, map_mul,
              map_inv, Equiv.Perm.mem_alternatingGroup.1 hqA,
              Equiv.Perm.mem_alternatingGroup.1 g.2]
            simp
          have hmem_UA : (⟨k * (g.1⁻¹ * q * g.1) * k⁻¹, hkuA⟩ : alternatingGroup (Fin 6)) ∈ UA := hku
          rw [hconj_UA] at hmem_UA
          have heq : g.1 * (k * (g.1⁻¹ * q * g.1) * k⁻¹) * g.1⁻¹ =
              (g.1 * k * g.1⁻¹) * q * (g.1 * k * g.1⁻¹)⁻¹ := by group
          rwa [heq] at hmem_UA
        rw [Subgroup.mem_normalizer_iff]
        intro p
        change p ∈ psl25Perm ↔ (g.1 * u * g.1⁻¹) * p * (g.1 * u * g.1⁻¹)⁻¹ ∈ psl25Perm
        constructor
        · intro hp
          exact hconj_u u hu p hp
        · intro hp
          have h1 := hconj_u u⁻¹ (U.inv_mem hu) ((g.1 * u * g.1⁻¹) * p * (g.1 * u * g.1⁻¹)⁻¹) hp
          have heq : (g.1 * u⁻¹ * g.1⁻¹) * ((g.1 * u * g.1⁻¹) * p * (g.1 * u * g.1⁻¹)⁻¹) *
              (g.1 * u⁻¹ * g.1⁻¹)⁻¹ = p := by group
          rwa [heq] at h1
      rw [normalizer_psl25Perm_eq_pgl25] at hU'_norm
      have hcardU : Nat.card U = 120 := by
        have hm := Subgroup.index_mul_card U
        have hP : Nat.card (Perm (Fin 6)) = 720 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
        rw [hidx, hP] at hm; omega
      have hcardU' : Nat.card U' = 120 := (nat_card_map_conj U g.1).trans hcardU
      rw [top_inf_eq]
      exact Subgroup.eq_of_le_of_card_ge hU'_norm (by rw [card_pgl25Perm, hcardU'])

end GeneralClassification

end GaloisGroups.E2E.Primitive
