import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.RREF

/-!
# Shared Even-Characteristic Orthogonal `K_{SN}` Bridge: Characteristic-2 Gauss Sums and `𝔽_{q²}`
(`OuterShared.Orth2fKSN.FieldGauss`)

This module proves:

1. the characteristic-`2` additive character `charTwoSign` and hyperbolic / anisotropic Gauss sums
   for all `q = 2^f` (`gaussSum_hyperbolic`, `gaussSum_hyperbolic_two`, `gaussSum_normF4`,
   `gaussSum_anisotropic_general`, `gaussSum_hyperbolic_pow`, `gaussSum_anisotropic_plus_hyperbolic`);
2. the quadratic-form counting lemma `card_quad_eq_of_gaussSum` for `|S|` and `|N₁|`;
3. the Artin–Schreier quadratic extension field `ASExt c₀` and existence of a primitive
   `(q + 1)`-th root of unity (`exists_primitive_mu`).
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups.E2E.Primitive.OuterShared

/-! ## 1. The Characteristic-2 Gauss Sum -/

section GaussSum

variable {F : Type*} [Field F] [Fintype F]

/-- The additive character `χ(x) = (-1)^{tr x}` attached to an additive map `tr : F →+ ZMod 2`.
In characteristic `2` the trace is additive, so `χ` is multiplicative. -/
def charTwoSign (tr : F →+ ZMod 2) (x : F) : ℤ := if tr x = 0 then 1 else -1

variable (tr : F →+ ZMod 2)

omit [Fintype F] in
theorem charTwoSign_add (x y : F) :
    charTwoSign tr (x + y) = charTwoSign tr x * charTwoSign tr y := by
  have key : ∀ a b : ZMod 2,
      (if a + b = 0 then (1 : ℤ) else -1) =
        (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by
    decide
  simp only [charTwoSign, map_add]
  exact key _ _

omit [Fintype F] in
@[simp] theorem charTwoSign_zero : charTwoSign tr 0 = 1 := by simp [charTwoSign]

/-- A non-trivial additive character of a finite field sums to zero. -/
theorem sum_charTwoSign_eq_zero (hsurj : Function.Surjective tr) :
    ∑ x : F, charTwoSign tr x = 0 := by
  obtain ⟨c, hc⟩ := hsurj 1
  have hsign : charTwoSign tr c = -1 := by simp [charTwoSign, hc]
  have h1 : ∑ x : F, charTwoSign tr (x + c) = ∑ x : F, charTwoSign tr x :=
    Fintype.sum_equiv (Equiv.addRight c) _ _ fun x => rfl
  have h2 : ∑ x : F, charTwoSign tr (x + c) = -∑ x : F, charTwoSign tr x := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [charTwoSign_add, hsign]; ring
  rw [h1] at h2
  linarith

/-- Summing a non-trivial additive character against a non-zero scalar gives zero. -/
theorem sum_charTwoSign_mul_eq_zero (hsurj : Function.Surjective tr) {a : F} (ha : a ≠ 0) :
    ∑ b : F, charTwoSign tr (a * b) = 0 := by
  have h1 : ∑ b : F, charTwoSign tr (a * b) = ∑ b : F, charTwoSign tr b :=
    Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ fun b => rfl
  rw [h1]
  exact sum_charTwoSign_eq_zero tr hsurj

/-- Characteristic-`2` Gauss sum of the hyperbolic plane: `∑_{a,b ∈ F} (-1)^{tr(ab)} = |F|`. -/
theorem gaussSum_hyperbolic (hsurj : Function.Surjective tr) :
    ∑ a : F, ∑ b : F, charTwoSign tr (a * b) = Fintype.card F := by
  rw [Finset.sum_eq_single (0 : F)]
  · simp
  · intro a _ ha
    exact sum_charTwoSign_mul_eq_zero tr hsurj ha
  · intro h
    exact absurd (Finset.mem_univ (0 : F)) h

/-- Orthogonal sum of two hyperbolic planes has character sum `q²`. -/
theorem gaussSum_hyperbolic_two (hsurj : Function.Surjective tr) :
    ∑ p : (F × F) × (F × F), charTwoSign tr (p.1.1 * p.1.2 + p.2.1 * p.2.2) =
      (Fintype.card F : ℤ) ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp_rw [charTwoSign_add]
  rw [← Finset.sum_mul_sum]
  simp only [Fintype.sum_prod_type, gaussSum_hyperbolic tr hsurj]
  ring

/-- The hyperbolic plane over `𝔽₂`: `∑_{(a,b)} (-1)^{ab} = 2`. -/
theorem gaussSum_hyperbolicF2 :
    ∑ p : ZMod 2 × ZMod 2, (if p.1 * p.2 = 0 then (1 : ℤ) else -1) = 2 := by
  rw [Fintype.sum_prod_type]
  decide

/-- Characteristic-`2` Gauss sum of the anisotropic norm form on `𝔽₄`: `∑_{v ∈ 𝔽₂²} (-1)^{N(v)} = -2`. -/
theorem gaussSum_normF4 :
    ∑ p : ZMod 2 × ZMod 2,
      (if p.1 * p.1 + p.1 * p.2 + p.2 * p.2 = 0 then (1 : ℤ) else -1) = -2 := by
  rw [Fintype.sum_prod_type]
  decide

/-- The norm form `N(a, b) = a² + ab + b²` of `𝔽₄` over `𝔽₂` is anisotropic. -/
theorem normF4_anisotropic (p : ZMod 2 × ZMod 2)
    (h : p.1 * p.1 + p.1 * p.2 + p.2 * p.2 = 0) : p = (0, 0) := by
  revert p
  decide

/-! ### 1b. General `q = 2^f` Artin–Schreier Quadratic Extension and Anisotropic Gauss Sum -/

section GeneralGaussSum

omit [Fintype F] in
theorem char2_add_self (x : F) (_h2 : CharP F 2) : x + x = 0 :=
  CharTwo.add_self_eq_zero x

omit [Fintype F] in
theorem char2_sub_eq_add (x y : F) (_h2 : CharP F 2) : x - y = x + y :=
  CharTwo.sub_eq_add x y

omit [Fintype F] in
theorem char2_neg_eq (x : F) (_h2 : CharP F 2) : -x = x :=
  CharTwo.neg_eq x

/-- In a finite field of characteristic `2`, the Frobenius squaring map `x ↦ x²` is bijective. -/
theorem sq_bijective_char2 [CharP F 2] : Function.Bijective (fun x : F => x ^ 2) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y hxy => ?_, rfl⟩
  have hxy' : x ^ 2 = y ^ 2 := hxy
  have h2 : (2 : F) = 0 := by rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
  have h0 : (x + y) ^ 2 = 0 := by
    calc (x + y) ^ 2 = x ^ 2 + (2 : F) * x * y + y ^ 2 := by ring
      _ = x ^ 2 + (0 : F) * x * y + y ^ 2 := by rw [h2]
      _ = x ^ 2 + y ^ 2 := by ring
      _ = x ^ 2 + x ^ 2 := by rw [hxy']
      _ = 0 := CharTwo.add_self_eq_zero _
  have hxy0 : x + y = 0 := sq_eq_zero_iff.1 h0
  calc x = (x + y) + y := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    _ = 0 + y := by rw [hxy0]
    _ = y := zero_add y

/-- The Artin–Schreier additive endomorphism `u ↦ u² + u` on a characteristic-`2` field. -/
def asEndo (F : Type*) [Field F] [CharP F 2] : F →+ F where
  toFun u := u ^ 2 + u
  map_zero' := by simp
  map_add' u v := by
    have h2 : (2 : F) = 0 := by rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
    calc (u + v) ^ 2 + (u + v)
        = (u ^ 2 + (2 : F) * u * v + v ^ 2) + (u + v) := by ring
      _ = (u ^ 2 + (0 : F) * u * v + v ^ 2) + (u + v) := by rw [h2]
      _ = (u ^ 2 + u) + (v ^ 2 + v) := by ring

omit [Fintype F] in
theorem asEndo_eq_zero_iff [CharP F 2] (u : F) : asEndo F u = 0 ↔ u = 0 ∨ u = 1 := by
  simp only [asEndo, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  have hfac : u ^ 2 + u = u * (u + 1) := by ring
  rw [hfac, mul_eq_zero]
  constructor
  · rintro (rfl | h1)
    · exact Or.inl rfl
    · right
      calc u = (u + 1) + 1 := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        _ = 0 + 1 := by rw [h1]
        _ = 1 := zero_add 1
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (CharTwo.add_self_eq_zero 1)

/-- In every finite field of characteristic `2`, there exists `c₀` such that `u² + u + c₀ ≠ 0`
for all `u`. -/
theorem exists_irred_as_c0 [CharP F 2] : ∃ c₀ : F, ∀ u : F, u ^ 2 + u + c₀ ≠ 0 := by
  have hnot_inj : ¬ Function.Injective (asEndo F) := fun hinj => by
    have h01 : asEndo F 0 = asEndo F 1 := by simp [asEndo, CharTwo.add_self_eq_zero]
    exact zero_ne_one (hinj h01)
  have hnot_surj : ¬ Function.Surjective (asEndo F) := fun hsurj =>
    hnot_inj ((Fintype.bijective_iff_surjective_and_card _).2 ⟨hsurj, rfl⟩).1
  rw [Function.Surjective] at hnot_surj
  push Not at hnot_surj
  obtain ⟨c₀, hc₀⟩ := hnot_surj
  refine ⟨c₀, fun u hu => hc₀ u ?_⟩
  calc asEndo F u = (u ^ 2 + u + c₀) + c₀ := by
        simp only [asEndo, AddMonoidHom.coe_mk, ZeroHom.coe_mk, add_assoc, CharTwo.add_self_eq_zero,
          add_zero]
    _ = 0 + c₀ := by rw [hu]
    _ = c₀ := zero_add c₀

/-- The Artin–Schreier trace `F →+ ZMod 2`, defined as `0` on `im(u ↦ u² + u)` and `1` on the
non-trivial coset. -/
noncomputable def asTrace (F : Type*) [Field F] [Fintype F] [CharP F 2] : F →+ ZMod 2 := by
  classical
  let im : AddSubgroup F := (asEndo F).range
  have hker_card : Nat.card (asEndo F).ker = 2 := by
    rw [Nat.card_eq_fintype_card]
    have hbij : Fintype.card (asEndo F).ker = ({0, 1} : Finset F).card := by
      refine Fintype.card_of_subtype ({0, 1} : Finset F) fun u => ?_
      simp [AddMonoidHom.mem_ker, asEndo_eq_zero_iff]
    rw [hbij]
    have h01 : (0 : F) ∉ ({1} : Finset F) := by simp [zero_ne_one]
    rw [Finset.card_insert_of_notMem h01, Finset.card_singleton]
  have him_mul : 2 * Nat.card im = Nat.card F := by
    have hiso := QuotientAddGroup.quotientKerEquivRange (asEndo F)
    have h1 : (asEndo F).ker.index = Nat.card im := by
      rw [AddSubgroup.index_eq_card, Nat.card_congr hiso.toEquiv]
    have hcard := AddSubgroup.card_mul_index (asEndo F).ker
    rw [hker_card, h1] at hcard
    exact hcard
  have hidx2 : im.index = 2 := by
    have him_pos : 0 < Nat.card im := Nat.card_pos
    have hcard := AddSubgroup.card_mul_index im
    have hmul : im.index * Nat.card im = 2 * Nat.card im := by
      rw [mul_comm, hcard, him_mul]
    exact Nat.mul_right_cancel him_pos hmul
  have hq2 : Fintype.card (F ⧸ im) = 2 := by
    rw [← Nat.card_eq_fintype_card, ← AddSubgroup.index_eq_card, hidx2]
  have h_not_mem_add : ∀ x y : F, x ∉ im → y ∉ im → x + y ∈ im := fun x y hx hy => by
    have hne : (QuotientAddGroup.mk (s := im) x : F ⧸ im) ≠ 0 := by
      simpa [QuotientAddGroup.eq_zero_iff] using hx
    have hne_y : (QuotientAddGroup.mk (s := im) y : F ⧸ im) ≠ 0 := by
      simpa [QuotientAddGroup.eq_zero_iff] using hy
    have hall : ∀ a b : F ⧸ im, a ≠ 0 → b ≠ 0 → a = b := fun a b ha hb => by
      have hcard2 : (Finset.univ : Finset (F ⧸ im)).card = 2 := by simp [hq2]
      have h0a : a ∈ (Finset.univ : Finset (F ⧸ im)).erase 0 := Finset.mem_erase.2 ⟨ha, Finset.mem_univ _⟩
      have h0b : b ∈ (Finset.univ : Finset (F ⧸ im)).erase 0 := Finset.mem_erase.2 ⟨hb, Finset.mem_univ _⟩
      have he1 : ((Finset.univ : Finset (F ⧸ im)).erase 0).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), hcard2]
      obtain ⟨c, hc⟩ := Finset.card_eq_one.1 he1
      rw [hc, Finset.mem_singleton] at h0a h0b
      exact h0a.trans h0b.symm
    have hxy_q := hall _ _ hne hne_y
    have hx_neg : -(QuotientAddGroup.mk (s := im) x : F ⧸ im) = QuotientAddGroup.mk (s := im) x := by
      rw [← QuotientAddGroup.mk_neg, CharTwo.neg_eq]
    have hsum_q : (QuotientAddGroup.mk (s := im) (x + y) : F ⧸ im) = 0 := by
      rw [QuotientAddGroup.mk_add, ← hxy_q, add_eq_zero_iff_eq_neg, hx_neg]
    exact (QuotientAddGroup.eq_zero_iff (x + y)).1 hsum_q
  refine
    { toFun := fun x => if x ∈ im then 0 else 1
      map_zero' := by simp [zero_mem im]
      map_add' := fun x y => by
        by_cases hx : x ∈ im <;> by_cases hy : y ∈ im
        · simp [hx, hy, add_mem hx hy]
        · have hxy : x + y ∉ im := fun h => hy (by
            have h1 := sub_mem h hx
            rw [CharTwo.sub_eq_add] at h1
            have h2 : (x + y) + x = y := by
              rw [add_comm x y, add_assoc, CharTwo.add_self_eq_zero, add_zero]
            exact h2 ▸ h1)
          simp [hx, hy, hxy]
        · have hxy : x + y ∉ im := fun h => hx (by
            have h1 := sub_mem h hy
            rw [CharTwo.sub_eq_add] at h1
            have h2 : (x + y) + y = x := by
              rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
            exact h2 ▸ h1)
          simp [hx, hy, hxy]
        · have hxy : x + y ∈ im := h_not_mem_add x y hx hy
          simp [hx, hy, hxy]; decide }

theorem asTrace_eq_zero_iff [CharP F 2] (x : F) : asTrace F x = 0 ↔ ∃ u : F, u ^ 2 + u = x := by
  classical
  simp only [asTrace, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  split_ifs with h
  · exact iff_of_true rfl h
  · refine iff_of_false (by decide) h

theorem asTrace_surjective [CharP F 2] : Function.Surjective (asTrace F) := by
  intro y
  fin_cases y
  · exact ⟨0, map_zero _⟩
  · obtain ⟨c₀, hc₀⟩ := exists_irred_as_c0 (F := F)
    refine ⟨c₀, ?_⟩
    cases h : asTrace F c₀ using Fin.cases with
    | zero =>
      exfalso
      obtain ⟨u, hu⟩ := (asTrace_eq_zero_iff c₀).1 h
      exact hc₀ u (by rw [hu, CharTwo.add_self_eq_zero])
    | succ i =>
      have : i = 0 := Fin.eq_zero i
      subst this; rfl

theorem asTrace_sq [CharP F 2] (x : F) : asTrace F (x ^ 2) = asTrace F x := by
  have h0 : asTrace F (x ^ 2 + x) = 0 := (asTrace_eq_zero_iff _).2 ⟨x, rfl⟩
  rw [map_add] at h0
  have h1 : asTrace F (x ^ 2) = -asTrace F x := eq_neg_of_add_eq_zero_left h0
  rw [h1]
  have hneg : ∀ a : ZMod 2, -a = a := by decide
  exact hneg _

/-- The Artin–Schreier norm `N(a, b) = a² + a b + c₀ b²` on `F × F`. -/
def normAS (c₀ : F) (p : F × F) : F :=
  p.1 ^ 2 + p.1 * p.2 + c₀ * p.2 ^ 2

omit [Fintype F] in
theorem normAS_eq_zero_iff [CharP F 2] {c₀ : F} (hc₀ : ∀ u : F, u ^ 2 + u + c₀ ≠ 0)
    (p : F × F) : normAS c₀ p = 0 ↔ p = (0, 0) := by
  constructor
  · intro hp
    by_cases hb : p.2 = 0
    · have ha2 : p.1 ^ 2 = 0 := by simpa [normAS, hb] using hp
      exact Prod.ext (sq_eq_zero_iff.1 ha2) hb
    · exfalso
      have hmul : ((p.1 / p.2) ^ 2 + (p.1 / p.2) + c₀) * p.2 ^ 2 = normAS c₀ p := by
        simp only [normAS]; field_simp [hb]
      rw [hp, mul_eq_zero] at hmul
      rcases hmul with hq | hb2
      · exact hc₀ (p.1 / p.2) hq
      · exact hb (sq_eq_zero_iff.1 hb2)
  · rintro rfl; simp [normAS]

/-- Every nonzero element `r ∈ Fˣ` has exactly `|F| + 1` preimages under `normAS c₀` when
`t² + t + c₀` has no root in `F`. -/
theorem card_normAS_fiber [CharP F 2] {c₀ : F} (hc₀ : ∀ u : F, u ^ 2 + u + c₀ ≠ 0)
    {r : F} (hr : r ≠ 0) :
    (Finset.univ.filter fun p : F × F => normAS c₀ p = r).card = Fintype.card F + 1 := by
  classical
  let S := Finset.univ.filter fun p : F × F => normAS c₀ p = r
  let S₀ := S.filter fun p : F × F => p.2 = 0
  let S₁ := S.filter fun p : F × F => p.2 ≠ 0
  have hpart : S.card = S₀.card + S₁.card := by
    rw [← Finset.card_filter_add_card_filter_not (fun p : F × F => p.2 = 0)]
  obtain ⟨a₀, ha₀_sq, ha₀_uniq⟩ := (Function.bijective_iff_existsUnique _).1 (sq_bijective_char2 (F := F)) r
  have hS₀ : S₀ = {(a₀, (0 : F))} := by
    ext p
    simp only [S₀, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hp2⟩
      have ha : p.1 ^ 2 = r := by simpa [normAS, hp2] using hp
      exact Prod.ext (ha₀_uniq p.1 ha) hp2
    · rintro rfl
      exact ⟨by simpa [normAS] using ha₀_sq, rfl⟩
  have hS₀_card : S₀.card = 1 := by rw [hS₀, Finset.card_singleton]
  let bOf : F → F := fun u =>
    Classical.choose ((Function.bijective_iff_existsUnique _).1 (sq_bijective_char2 (F := F))
      (r / (u ^ 2 + u + c₀)))
  have hbOf_sq : ∀ u : F, (bOf u) ^ 2 = r / (u ^ 2 + u + c₀) := fun u =>
    (Classical.choose_spec ((Function.bijective_iff_existsUnique _).1 (sq_bijective_char2 (F := F))
      (r / (u ^ 2 + u + c₀)))).1
  have hbOf_nz : ∀ u : F, bOf u ≠ 0 := fun u hb0 => by
    have h := hbOf_sq u
    rw [hb0, zero_pow (by decide)] at h
    exact div_ne_zero hr (hc₀ u) h.symm
  have hS₁_card : S₁.card = Fintype.card F := by
    symm
    refine Finset.card_bij (fun u _ => (u * bOf u, bOf u)) ?_ ?_ ?_
    · intro u _
      simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, hbOf_nz u⟩
      have h1 : normAS c₀ (u * bOf u, bOf u) = (u ^ 2 + u + c₀) * (bOf u) ^ 2 := by
        simp only [normAS]; ring
      rw [h1, hbOf_sq u, mul_div_cancel₀ _ (hc₀ u)]
    · intro u₁ _ u₂ _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only at h1 h2
      rw [h2] at h1
      exact mul_right_cancel₀ (hbOf_nz u₂) h1
    · intro p hp
      simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨p.1 / p.2, Finset.mem_univ _, ?_⟩
      have hdenom_nz : (p.1 / p.2) ^ 2 + (p.1 / p.2) + c₀ ≠ 0 := hc₀ (p.1 / p.2)
      have hmul : p.2 ^ 2 * ((p.1 / p.2) ^ 2 + (p.1 / p.2) + c₀) = r := by
        rw [← hp.1]; simp only [normAS]; field_simp [hp.2]
      have hsq : p.2 ^ 2 = r / ((p.1 / p.2) ^ 2 + (p.1 / p.2) + c₀) :=
        eq_div_of_mul_eq hdenom_nz hmul
      have hb_eq : bOf (p.1 / p.2) = p.2 :=
        ((Classical.choose_spec ((Function.bijective_iff_existsUnique _).1
          (sq_bijective_char2 (F := F)) (r / ((p.1 / p.2) ^ 2 + (p.1 / p.2) + c₀)))).2 p.2 hsq).symm
      rw [hb_eq, div_mul_cancel₀ _ hp.2]
  rw [hpart, hS₀_card, hS₁_card, add_comm]

/-- General characteristic-`2` anisotropic Gauss sum (`q = 2^f`):
`∑_{p ∈ F × F} (-1)^{tr(c · N(p))} = -q` for every nonzero `c ∈ Fˣ` and surjective `tr : F →+ ZMod 2`. -/
theorem gaussSum_anisotropic_general [CharP F 2] (hsurj : Function.Surjective tr)
    {c₀ : F} (hc₀ : ∀ u : F, u ^ 2 + u + c₀ ≠ 0) {c : F} (hc : c ≠ 0) :
    ∑ p : F × F, charTwoSign tr (c * normAS c₀ p) = -(Fintype.card F : ℤ) := by
  classical
  have hfib := Finset.sum_fiberwise (Finset.univ : Finset (F × F)) (normAS c₀)
    (fun p => charTwoSign tr (c * normAS c₀ p))
  have hfib' : ∑ r : F, ∑ p ∈ Finset.univ.filter (fun p : F × F => normAS c₀ p = r),
      charTwoSign tr (c * normAS c₀ p) =
      ∑ p : F × F, charTwoSign tr (c * normAS c₀ p) := hfib
  rw [← hfib']
  have hsum_r : ∀ r : F,
      (∑ p ∈ Finset.univ.filter (fun p : F × F => normAS c₀ p = r),
        charTwoSign tr (c * normAS c₀ p)) =
      ((Finset.univ.filter fun p : F × F => normAS c₀ p = r).card : ℤ) *
        charTwoSign tr (c * r) := fun r => by
    rw [Finset.sum_congr rfl fun p hp => by
      rw [(Finset.mem_filter.1 hp).2], Finset.sum_const, nsmul_eq_mul]
  simp_rw [hsum_r]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F))]
  have h0_card : (Finset.univ.filter fun p : F × F => normAS c₀ p = 0).card = 1 := by
    have hset : (Finset.univ.filter fun p : F × F => normAS c₀ p = 0) = {((0 : F), (0 : F))} := by
      ext p; simp [normAS_eq_zero_iff hc₀]
    rw [hset, Finset.card_singleton]
  have h0_term : ((Finset.univ.filter fun p : F × F => normAS c₀ p = 0).card : ℤ) *
      charTwoSign tr (c * 0) = 1 := by
    rw [h0_card]; simp
  have hnz_terms : (∑ r ∈ Finset.univ.erase (0 : F),
      ((Finset.univ.filter fun p : F × F => normAS c₀ p = r).card : ℤ) *
        charTwoSign tr (c * r)) =
      ((Fintype.card F : ℤ) + 1) * ∑ r ∈ Finset.univ.erase (0 : F), charTwoSign tr (c * r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [card_normAS_fiber hc₀ (Finset.ne_of_mem_erase hr)]
    push_cast; ring
  have hsum_c : ∑ r ∈ Finset.univ.erase (0 : F), charTwoSign tr (c * r) = -1 := by
    have htot := sum_charTwoSign_mul_eq_zero tr hsurj hc
    rw [← Finset.add_sum_erase Finset.univ (fun r => charTwoSign tr (c * r)) (Finset.mem_univ (0 : F)),
      mul_zero, charTwoSign_zero] at htot
    linarith
  rw [h0_term, hnz_terms, hsum_c]
  ring

end GeneralGaussSum

end GaussSum

/-! ## 2. Quadratic Counting from Gauss Sums -/

section QuadCounting

variable {F : Type*} [Field F] [Fintype F]

/-- Multiplicative Gauss sum of an `m`-fold hyperbolic space `(F × F)^m`. -/
theorem gaussSum_hyperbolic_pow (tr : F →+ ZMod 2) (hsurj : Function.Surjective tr)
    (m : ℕ) {c : F} (hc : c ≠ 0) :
    ∑ v : Fin m → F × F,
      charTwoSign tr (c * ∑ i : Fin m, (v i).1 * (v i).2) = (Fintype.card F : ℤ) ^ m := by
  have heq : ∀ v : Fin m → F × F,
      charTwoSign tr (c * ∑ i : Fin m, (v i).1 * (v i).2) =
        ∏ i : Fin m, charTwoSign tr ((c * (v i).1) * (v i).2) := fun v => by
    suffices h : ∀ s : Finset (Fin m),
        charTwoSign tr (∑ i ∈ s, (c * (v i).1) * (v i).2) =
          ∏ i ∈ s, charTwoSign tr ((c * (v i).1) * (v i).2) by
      rw [Finset.mul_sum]
      simp_rw [← mul_assoc]
      exact h Finset.univ
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert i s his ih =>
      rw [Finset.sum_insert his, Finset.prod_insert his, charTwoSign_add, ih]
  simp_rw [heq, ← Fintype.prod_sum (fun i (p : F × F) => charTwoSign tr ((c * p.1) * p.2))]
  have hsingle : (∑ p : F × F, charTwoSign tr ((c * p.1) * p.2)) = Fintype.card F := by
    rw [Fintype.sum_prod_type]
    have heq2 : ∑ a : F, ∑ b : F, charTwoSign tr ((c * a) * b) =
        ∑ a : F, ∑ b : F, charTwoSign tr (a * b) :=
      Fintype.sum_equiv (Equiv.mulLeft₀ c hc) _ _ fun _ => rfl
    rw [heq2, gaussSum_hyperbolic tr hsurj]
  rw [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Multiplicative Gauss sum of an `(m - 1)`-fold hyperbolic plane plus one anisotropic norm plane. -/
theorem gaussSum_anisotropic_plus_hyperbolic [CharP F 2]
    (tr : F →+ ZMod 2) (hsurj : Function.Surjective tr)
    (m : ℕ) {c₀ : F} (hc₀ : ∀ u : F, u ^ 2 + u + c₀ ≠ 0) {c : F} (hc : c ≠ 0) :
    ∑ v : (Fin m → F × F) × (F × F),
      charTwoSign tr (c * ((∑ i : Fin m, (v.1 i).1 * (v.1 i).2) + normAS c₀ v.2)) =
        -(Fintype.card F : ℤ) ^ (m + 1) := by
  rw [Fintype.sum_prod_type]
  have hmul : ∀ (v₁ : Fin m → F × F) (v₂ : F × F),
      charTwoSign tr (c * ((∑ i : Fin m, (v₁ i).1 * (v₁ i).2) + normAS c₀ v₂)) =
        charTwoSign tr (c * ∑ i : Fin m, (v₁ i).1 * (v₁ i).2) * charTwoSign tr (c * normAS c₀ v₂) :=
    fun v₁ v₂ => by rw [mul_add, charTwoSign_add]
  simp_rw [hmul, ← Finset.sum_mul_sum, gaussSum_hyperbolic_pow tr hsurj m hc,
    gaussSum_anisotropic_general tr hsurj hc₀ hc]
  ring

/-- Additive character orthogonality over a finite field of characteristic `2`:
`∑_{a ∈ F} (-1)^{tr(a x)} = |F|` if `x = 0`, else `0`. -/
theorem sum_charTwoSign_indicator (tr : F →+ ZMod 2) (hsurj : Function.Surjective tr) (x : F) :
    ∑ a : F, charTwoSign tr (a * x) = if x = 0 then (Fintype.card F : ℤ) else 0 := by
  split_ifs with hx
  · subst hx; simp
  · simp_rw [mul_comm _ x]
    exact sum_charTwoSign_mul_eq_zero tr hsurj hx

/-- Vector-space cardinality counting for any quadratic form `Q : V → F` whose nontrivial Gauss
sums equal `ε * |F|^{m₀}`. -/
theorem card_quad_eq_of_gaussSum [CharP F 2] (tr : F →+ ZMod 2) (hsurj : Function.Surjective tr)
    {V : Type*} [Fintype V] (Q : V → F) (m₀ : ℕ) (ε : ℤ)
    (hcardV : (Fintype.card V : ℤ) = (Fintype.card F : ℤ) ^ (2 * m₀))
    (hgauss : ∀ a : F, a ≠ 0 → ∑ v : V, charTwoSign tr (a * Q v) = ε * (Fintype.card F : ℤ) ^ m₀) :
    ((Finset.univ.filter fun v : V => Q v = 0).card : ℤ) * (Fintype.card F : ℤ) =
        (Fintype.card F : ℤ) ^ (2 * m₀) + ε * (Fintype.card F : ℤ) ^ m₀ * ((Fintype.card F : ℤ) - 1) ∧
      ∀ c : F, c ≠ 0 → ((Finset.univ.filter fun v : V => Q v = c).card : ℤ) * (Fintype.card F : ℤ) =
        (Fintype.card F : ℤ) ^ (2 * m₀) - ε * (Fintype.card F : ℤ) ^ m₀ := by
  have hcount : ∀ c : F,
      ((Finset.univ.filter fun v : V => Q v = c).card : ℤ) * (Fintype.card F : ℤ) =
        (Fintype.card F : ℤ) ^ (2 * m₀) +
          ε * (Fintype.card F : ℤ) ^ m₀ * ∑ a ∈ Finset.univ.erase (0 : F), charTwoSign tr (a * c) := by
    intro c
    have hsum1 : ∑ v : V, ∑ a : F, charTwoSign tr (a * (Q v - c)) =
        ((Finset.univ.filter fun v : V => Q v = c).card : ℤ) * (Fintype.card F : ℤ) := by
      have h_ind : ∀ v : V, ∑ a : F, charTwoSign tr (a * (Q v - c)) =
          if Q v = c then (Fintype.card F : ℤ) else 0 := fun v => by
        rw [sum_charTwoSign_indicator tr hsurj (Q v - c), sub_eq_zero]
      simp_rw [h_ind]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [← hsum1, Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F))]
    have h0 : ∑ v : V, charTwoSign tr ((0 : F) * (Q v - c)) = (Fintype.card F : ℤ) ^ (2 * m₀) := by
      simp [hcardV]
    have hnz : ∀ a ∈ Finset.univ.erase (0 : F),
        ∑ v : V, charTwoSign tr (a * (Q v - c)) =
          ε * (Fintype.card F : ℤ) ^ m₀ * charTwoSign tr (a * c) := fun a ha => by
      have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
      have hterm : ∀ v : V, charTwoSign tr (a * (Q v - c)) =
          charTwoSign tr (a * Q v) * charTwoSign tr (a * c) := fun v => by
        rw [mul_sub, CharTwo.sub_eq_add, charTwoSign_add]
      simp_rw [hterm, ← Finset.sum_mul, hgauss a ha0]
    rw [h0, Finset.sum_congr rfl hnz, ← Finset.mul_sum]
  refine ⟨?_, fun c hc => ?_⟩
  · have hsum0 : ∑ a ∈ Finset.univ.erase (0 : F), charTwoSign tr (a * 0) = (Fintype.card F : ℤ) - 1 := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Nat.cast_sub Fintype.card_pos]
    rw [hcount 0, hsum0]
  · have hsumc : ∑ a ∈ Finset.univ.erase (0 : F), charTwoSign tr (a * c) = -1 := by
      have htot := sum_charTwoSign_mul_eq_zero tr hsurj hc
      simp_rw [mul_comm c _] at htot
      rw [← Finset.add_sum_erase Finset.univ (fun a => charTwoSign tr (a * c)) (Finset.mem_univ (0 : F)),
        zero_mul, charTwoSign_zero] at htot
      linarith
    rw [hcount c, hsumc]
    ring

end QuadCounting

/-! ## 3. Artin–Schreier Quadratic Extension Field `ASExt` and Cyclic `μ_{q+1}` -/

section ASExtField

/-- Elements of the Artin–Schreier quadratic extension `𝔽_q[t]/(t² + t + c₀)` over `F`. -/
@[ext]
structure ASExt {F : Type*} (c₀ : F) where
  fst : F
  snd : F
deriving DecidableEq

variable {F : Type*} [Field F] [Fintype F]

instance {c₀ : F} : Fintype (ASExt c₀) :=
  Fintype.ofEquiv (F × F) ⟨fun p => ⟨p.1, p.2⟩, fun x => (x.fst, x.snd), fun _ => rfl, fun _ => rfl⟩

omit [Field F] in
theorem card_asExt (c₀ : F) : Fintype.card (ASExt c₀) = Fintype.card F ^ 2 := by
  rw [Fintype.card_congr ⟨fun x => (x.fst, x.snd), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩,
    Fintype.card_prod, sq]

/-- Multiplication in `𝔽_q[t]/(t² + t + c₀)`. -/
def asMul {c₀ : F} (x y : ASExt c₀) : ASExt c₀ :=
  ⟨x.fst * y.fst + c₀ * (x.snd * y.snd), x.fst * y.snd + x.snd * y.fst + x.snd * y.snd⟩

/-- Multiplicative inverse in `𝔽_q[t]/(t² + t + c₀)` via `x⁻¹ = σ(x) / N(x)`. -/
noncomputable def asInv [CharP F 2] {c₀ : F} (x : ASExt c₀) : ASExt c₀ := by
  classical
  let nm := normAS c₀ (x.fst, x.snd)
  exact if nm = 0 then ⟨0, 0⟩ else ⟨(x.fst + x.snd) / nm, x.snd / nm⟩

/-- `ASExt c₀` is a finite field of order `q²` whenever `u² + u + c₀ ≠ 0` for all `u : F`. -/
@[instance_reducible]
noncomputable def asExtField [CharP F 2] {c₀ : F} (hc₀ : ∀ u : F, u ^ 2 + u + c₀ ≠ 0) : Field (ASExt c₀) :=
  let _instAdd : Add (ASExt c₀) := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
  let _instZero : Zero (ASExt c₀) := ⟨⟨0, 0⟩⟩
  let _instNeg : Neg (ASExt c₀) := ⟨fun x => x⟩
  let _instSub : Sub (ASExt c₀) := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
  let _instMul : Mul (ASExt c₀) := ⟨asMul⟩
  let _instOne : One (ASExt c₀) := ⟨⟨1, 0⟩⟩
  let _instInv : Inv (ASExt c₀) := ⟨asInv⟩
  let instCR : CommRing (ASExt c₀) :=
    { add := fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩,
      add_assoc := fun a b c => ASExt.ext (add_assoc _ _ _) (add_assoc _ _ _),
      zero := ⟨0, 0⟩,
      zero_add := fun a => ASExt.ext (zero_add _) (zero_add _),
      add_zero := fun a => ASExt.ext (add_zero _) (add_zero _),
      nsmul := nsmulRec,
      neg := fun x => x,
      sub := fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩,
      sub_eq_add_neg := fun _ _ => rfl,
      zsmul := zsmulRec,
      neg_add_cancel := fun a => ASExt.ext (CharTwo.add_self_eq_zero _) (CharTwo.add_self_eq_zero _),
      add_comm := fun a b => ASExt.ext (add_comm _ _) (add_comm _ _),
      mul := asMul,
      mul_assoc := fun a b c => by
        change asMul (asMul a b) c = asMul a (asMul b c)
        exact ASExt.ext (by simp only [asMul]; ring) (by simp only [asMul]; ring),
      one := ⟨1, 0⟩,
      one_mul := fun a => by
        change asMul ⟨1, 0⟩ a = a
        exact ASExt.ext (by simp only [asMul, one_mul, zero_mul, mul_zero, add_zero])
          (by simp only [asMul, one_mul, zero_mul, add_zero]),
      mul_one := fun a => by
        change asMul a ⟨1, 0⟩ = a
        exact ASExt.ext (by simp only [asMul, mul_one, mul_zero, add_zero])
          (by simp only [asMul, mul_zero, mul_one, zero_add, add_zero]),
      left_distrib := fun a b c => by
        change asMul a ⟨b.fst + c.fst, b.snd + c.snd⟩ =
          ⟨(asMul a b).fst + (asMul a c).fst, (asMul a b).snd + (asMul a c).snd⟩
        exact ASExt.ext (by simp only [asMul]; ring) (by simp only [asMul]; ring),
      right_distrib := fun a b c => by
        change asMul ⟨a.fst + b.fst, a.snd + b.snd⟩ c =
          ⟨(asMul a c).fst + (asMul b c).fst, (asMul a c).snd + (asMul b c).snd⟩
        exact ASExt.ext (by simp only [asMul]; ring) (by simp only [asMul]; ring),
      zero_mul := fun a => by
        change asMul ⟨0, 0⟩ a = ⟨0, 0⟩
        exact ASExt.ext (by simp only [asMul, zero_mul, mul_zero, add_zero])
          (by simp only [asMul, zero_mul, add_zero]),
      mul_zero := fun a => by
        change asMul a ⟨0, 0⟩ = ⟨0, 0⟩
        exact ASExt.ext (by simp only [asMul, mul_zero, add_zero])
          (by simp only [asMul, mul_zero, add_zero]),
      mul_comm := fun a b => by
        change asMul a b = asMul b a
        exact ASExt.ext (by simp only [asMul]; ring) (by simp only [asMul]; ring) }
  { toCommRing := instCR,
    inv := asInv,
    exists_pair_ne := ⟨⟨0, 0⟩, ⟨1, 0⟩, fun h => zero_ne_one (congrArg ASExt.fst h)⟩,
    mul_inv_cancel := fun a ha => by
      have hnm : normAS c₀ (a.fst, a.snd) ≠ 0 := fun h0 => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj ((normAS_eq_zero_iff hc₀ (a.fst, a.snd)).1 h0)
        exact ha (ASExt.ext h1 h2)
      have hinv_eq : asInv a = ⟨(a.fst + a.snd) / normAS c₀ (a.fst, a.snd),
          a.snd / normAS c₀ (a.fst, a.snd)⟩ := by
        classical
        simp only [asInv]
        split_ifs with h0
        · exact absurd h0 hnm
        · rfl
      change asMul a (asInv a) = ⟨1, 0⟩
      apply ASExt.ext
      · dsimp only [asMul]
        rw [hinv_eq]
        have hsum : a.fst * ((a.fst + a.snd) / normAS c₀ (a.fst, a.snd)) +
            c₀ * (a.snd * (a.snd / normAS c₀ (a.fst, a.snd))) =
            normAS c₀ (a.fst, a.snd) / normAS c₀ (a.fst, a.snd) := by
          simp only [normAS]; ring
        rw [hsum, div_self hnm]
      · dsimp only [asMul]
        rw [hinv_eq]
        field_simp [hnm]
        rw [show a.snd * (a.fst + (a.fst + a.snd) + a.snd) =
            a.snd * ((a.fst + a.fst) + (a.snd + a.snd)) by ring,
          CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, mul_zero, mul_zero],
    inv_zero := by
      classical
      change asInv ⟨0, 0⟩ = ⟨0, 0⟩
      simp [asInv, normAS],
    nnqsmul := _, nnqsmul_def := fun _ _ => rfl,
    qsmul := _, qsmul_def := fun _ _ => rfl }

omit [Fintype F] in
theorem normAS_asMul [CharP F 2] (c₀ : F) (x y : ASExt c₀) :
    normAS c₀ (let z := asMul x y; (z.fst, z.snd)) =
      normAS c₀ (x.fst, x.snd) * normAS c₀ (y.fst, y.snd) := by
  have h2 : (2 : F) = 0 := by rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
  have hsq2 : ∀ a b : F, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    calc (a + b) ^ 2 = a ^ 2 + (2 : F) * a * b + b ^ 2 := by ring
      _ = a ^ 2 + (0 : F) * a * b + b ^ 2 := by rw [h2]
      _ = a ^ 2 + b ^ 2 := by ring
  simp only [normAS, asMul]
  rw [hsq2, hsq2, hsq2]
  calc (x.fst * y.fst) ^ 2 + (c₀ * (x.snd * y.snd)) ^ 2 +
        (x.fst * y.fst + c₀ * (x.snd * y.snd)) * (x.fst * y.snd + x.snd * y.fst + x.snd * y.snd) +
        c₀ * ((x.fst * y.snd) ^ 2 + (x.snd * y.fst) ^ 2 + (x.snd * y.snd) ^ 2)
      = (x.fst ^ 2 + x.fst * x.snd + c₀ * x.snd ^ 2) * (y.fst ^ 2 + y.fst * y.snd + c₀ * y.snd ^ 2) +
          (c₀ * x.snd ^ 2 * y.snd ^ 2 + c₀ * x.snd ^ 2 * y.snd ^ 2) := by ring
    _ = (x.fst ^ 2 + x.fst * x.snd + c₀ * x.snd ^ 2) * (y.fst ^ 2 + y.fst * y.snd + c₀ * y.snd ^ 2) := by
        rw [CharTwo.add_self_eq_zero, add_zero]

/-- Existence of a primitive `(q + 1)`-th root of unity in `μ_{q+1} ⊆ (ASExt c₀)ˣ`. -/
theorem exists_primitive_mu [CharP F 2] {c₀ : F} (hc₀ : ∀ u : F, u ^ 2 + u + c₀ ≠ 0) :
    let _ : Field (ASExt c₀) := asExtField hc₀
    ∃ g : (ASExt c₀)ˣ, normAS c₀ (g.1.fst, g.1.snd) = 1 ∧ orderOf g = Fintype.card F + 1 := by
  let _ : Field (ASExt c₀) := asExtField hc₀
  have hzero : (0 : ASExt c₀) = ⟨0, 0⟩ := rfl
  have hone : (1 : ASExt c₀) = ⟨1, 0⟩ := rfl
  have hmul : ∀ a b : ASExt c₀, a * b = asMul a b := fun _ _ => rfl
  let normHom : (ASExt c₀)ˣ →* Fˣ :=
    { toFun := fun x => Units.mk0 (normAS c₀ (x.1.fst, x.1.snd)) (fun h0 => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj ((normAS_eq_zero_iff hc₀ (x.1.fst, x.1.snd)).1 h0)
        exact x.ne_zero (by rw [hzero]; exact ASExt.ext h1 h2))
      map_one' := Units.ext (by
        change normAS c₀ ((1 : ASExt c₀).fst, (1 : ASExt c₀).snd) = 1
        rw [hone]; simp [normAS])
      map_mul' := fun x y => Units.ext (by
        change normAS c₀ ((x.1 * y.1).fst, (x.1 * y.1).snd) =
          normAS c₀ (x.1.fst, x.1.snd) * normAS c₀ (y.1.fst, y.1.snd)
        rw [hmul]
        exact normAS_asMul c₀ x.1 y.1) }
  have hker_card : Nat.card normHom.ker = Fintype.card F + 1 := by
    rw [Nat.card_eq_fintype_card]
    have hbij : Fintype.card normHom.ker =
        Fintype.card { p : F × F // normAS c₀ p = 1 } :=
      Fintype.card_congr
        ⟨fun x => ⟨(x.1.1.fst, x.1.1.snd), congrArg Units.val x.2⟩,
         fun p => ⟨Units.mk0 ⟨p.1.1, p.1.2⟩ (fun h0 => by
            have hp1 := p.2
            rw [hzero] at h0
            have hp0 : p.1 = (0, 0) := Prod.ext (congrArg ASExt.fst h0) (congrArg ASExt.snd h0)
            rw [hp0] at hp1
            simp [normAS] at hp1),
          Units.ext p.2⟩,
         fun ⟨x, _⟩ => Subtype.ext (Units.ext (ASExt.ext rfl rfl)),
         fun ⟨p, _⟩ => Subtype.ext (Prod.ext rfl rfl)⟩
    have hsub : Fintype.card { p : F × F // normAS c₀ p = 1 } =
        (Finset.univ.filter fun p : F × F => normAS c₀ p = 1).card :=
      Fintype.card_of_subtype _ fun p => by simp
    rw [hbij, hsub, card_normAS_fiber hc₀ one_ne_zero]
  have : IsCyclic normHom.ker := inferInstance
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := normHom.ker)
  refine ⟨g.1, congrArg Units.val g.2, ?_⟩
  have hord : orderOf g = Nat.card normHom.ker := orderOf_eq_card_of_forall_mem_zpowers hg
  have hcoe : orderOf (g : (ASExt c₀)ˣ) = orderOf g :=
    Nat.dvd_antisymm
      (orderOf_dvd_iff_pow_eq_one.2 (by
        simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val (pow_orderOf_eq_one g)))
      (orderOf_dvd_iff_pow_eq_one.2 (Subtype.ext (by
        simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using pow_orderOf_eq_one (g : (ASExt c₀)ˣ))))
  rw [hcoe, hord, hker_card]

end ASExtField

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN
