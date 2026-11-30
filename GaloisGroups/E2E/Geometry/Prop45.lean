import GaloisGroups.E2E.Geometry.AffineStructure
import GaloisGroups.E2E.Geometry.Assumed

/-!
# Proposition 4.5: two-transitive groups of large order

**Proposition 4.5.** Let `G` be a `2`-transitive group of degree `n > 3481` that is not
`3`-transitive, with `|G| > n^4`. Then `G` belongs to one of the families (P), (L), (Y), (Q).

The proof goes through the list of `2`-transitive groups: Burnside's theorem splits the affine and
the almost simple cases (`BurnsideTwoTransitive`); in the affine case `G = V ⋊ G₀` (`affine_coords'`)
and Hering's theorem lists `G₀` (`HeringTheorem`); the almost simple case is the order-annotated list
`TwoTransitiveAlmostSimpleList`. The classical group orders are WP-5's (`GammaLOrderBound`,
`PGammaL2OrderBound`), and the hyperplane action is identified with the point action by WP-5's
`HyperplanePointIso`.

* `order_bound_*`: the order inequalities of the proof, with `e ≤ q` for `q = p^e`.
* `ASL_three_trans_of_card_two`: `ASL_a(2)`, `a ≥ 3`, is `3`-transitive (the groups `AGL_a(2)`).
* `tr_affineImage_addEquiv`: an additive bijection carries `V ⋊ S` to `W ⋊ S'`.
* `prop45_affine`, `prop45_almostSimple`, `prop45`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv MulAction GaloisGroups GaloisGroups.E2E

open scoped LinearAlgebra.Projectivization

/-! ### Order inequalities -/

section Arith

theorem e_le_q {p e : ℕ} (hp : p.Prime) : e ≤ p ^ e := (Nat.lt_pow_self hp.one_lt).le

theorem two_le_q {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) : 2 ≤ p ^ e :=
  le_trans hp.two_le (Nat.le_self_pow (by omega) p)

theorem order_bound_U3 {q e : ℕ} (he : e ≤ q) (hq : 2 ≤ q) :
    q ^ 3 * (q ^ 3 + 1) * (q ^ 2 - 1) * (2 * e) ≤ (q ^ 3 + 1) ^ 4 := by
  have h1 : q ^ 3 * (q ^ 3 + 1) * (q ^ 2 - 1) * (2 * e) ≤ q ^ 3 * (q ^ 3 + 1) * q ^ 2 * (2 * q) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.mul_le_mul_left _ he)
  refine h1.trans ?_
  have h2 : q ^ 3 * (q ^ 3 + 1) * q ^ 2 * (2 * q) = 2 * (q ^ 3) ^ 2 * (q ^ 3 + 1) := by ring
  rw [h2]
  generalize q ^ 3 = x
  nlinarith [Nat.zero_le x, Nat.zero_le (x ^ 2), Nat.zero_le (x ^ 3)]

theorem order_bound_Sz {q e : ℕ} (he : e ≤ q) :
    q ^ 2 * (q ^ 2 + 1) * (q - 1) * e ≤ (q ^ 2 + 1) ^ 4 := by
  have h1 : q ^ 2 * (q ^ 2 + 1) * (q - 1) * e ≤ q ^ 2 * (q ^ 2 + 1) * q * q :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) he
  refine h1.trans ?_
  have h2 : q ^ 2 * (q ^ 2 + 1) * q * q = (q ^ 2) ^ 2 * (q ^ 2 + 1) := by ring
  rw [h2]
  generalize q ^ 2 = x
  nlinarith [Nat.zero_le x, Nat.zero_le (x ^ 2), Nat.zero_le (x ^ 3)]

theorem order_bound_Ree {q e : ℕ} (he : e ≤ q) :
    q ^ 3 * (q ^ 3 + 1) * (q - 1) * e ≤ (q ^ 3 + 1) ^ 4 := by
  have h1 : q ^ 3 * (q ^ 3 + 1) * (q - 1) * e ≤ q ^ 3 * (q ^ 3 + 1) * q * q :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) he
  refine h1.trans ?_
  have hqq : q * q ≤ q ^ 3 * q ^ 3 := by
    rcases Nat.eq_zero_or_pos q with h | h
    · simp [h]
    · exact Nat.mul_le_mul (Nat.le_self_pow (by norm_num) q) (Nat.le_self_pow (by norm_num) q)
  have h2 : q ^ 3 * (q ^ 3 + 1) * q * q = q ^ 3 * (q * q) * (q ^ 3 + 1) := by ring
  rw [h2]
  have h3 : q ^ 3 * (q * q) * (q ^ 3 + 1) ≤ q ^ 3 * (q ^ 3 * q ^ 3) * (q ^ 3 + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hqq)
  refine h3.trans ?_
  generalize q ^ 3 = x
  nlinarith [Nat.zero_le x, Nat.zero_le (x ^ 2), Nat.zero_le (x ^ 3)]

theorem order_bound_PGL2 {q e : ℕ} (he : e ≤ q) :
    (q + 1) * q * (q - 1) * e ≤ (q + 1) ^ 4 := by
  have h1 : (q + 1) * q * (q - 1) * e ≤ (q + 1) * (q + 1) * (q + 1) * (q + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)) (by omega)
  exact h1.trans (le_of_eq (by ring))

theorem order_bound_GL1 {q f : ℕ} (hf : f ≤ q) (hq : 1 ≤ q) : q * ((q - 1) * f) ≤ q ^ 4 := by
  have h1 : q * ((q - 1) * f) ≤ q * (q * q) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.sub_le _ _) hf)
  refine h1.trans ?_
  calc q * (q * q) = q ^ 3 := by ring
    _ ≤ q ^ 4 := Nat.pow_le_pow_right hq (by norm_num)

theorem order_bound_GL2 {q f : ℕ} (hf : f ≤ q) (hq : 1 ≤ q) :
    q ^ 2 * ((q ^ 2 - 1) * (q ^ 2 - q) * f) ≤ (q ^ 2) ^ 4 := by
  have h1 : q ^ 2 * ((q ^ 2 - 1) * (q ^ 2 - q) * f) ≤ q ^ 2 * (q ^ 2 * q ^ 2 * q) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)) hf)
  refine h1.trans ?_
  calc q ^ 2 * (q ^ 2 * q ^ 2 * q) = q ^ 7 := by ring
    _ ≤ q ^ 8 := Nat.pow_le_pow_right hq (by norm_num)
    _ = (q ^ 2) ^ 4 := by ring

theorem order_bound_G2 {q f : ℕ} (hf : f ≤ q) (hq : 1 ≤ q) :
    q ^ 6 * (q ^ 6 * (q ^ 6 - 1) * (q ^ 2 - 1) * (q - 1) * f) ≤ (q ^ 6) ^ 4 := by
  have h1 : q ^ 6 * (q ^ 6 * (q ^ 6 - 1) * (q ^ 2 - 1) * (q - 1) * f) ≤
      q ^ 6 * (q ^ 6 * q ^ 6 * q ^ 2 * q * q) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.sub_le _ _)) (Nat.sub_le _ _)) hf)
  refine h1.trans ?_
  calc q ^ 6 * (q ^ 6 * q ^ 6 * q ^ 2 * q * q) = q ^ 22 := by ring
    _ ≤ q ^ 24 := Nat.pow_le_pow_right hq (by norm_num)
    _ = (q ^ 6) ^ 4 := by ring

end Arith

/-! ### The groups `AGL_a(2)` are `3`-transitive -/

section F2

variable {K : Type} [Field K]

theorem eq_zero_or_one_of_card_two [Finite K] (hK : Nat.card K = 2) (s : K) : s = 0 ∨ s = 1 := by
  classical
  by_contra h
  push_neg at h
  have : Fintype K := Fintype.ofFinite K
  have h3 : 3 ≤ Fintype.card K := by
    have : ({0, 1, s} : Finset K).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h.2.symm]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨zero_ne_one, h.1.symm⟩
    rw [← this]
    exact Finset.card_le_univ _
  rw [Fintype.card_eq_nat_card] at h3
  omega

theorem one_add_one_of_card_two [Finite K] (hK : Nat.card K = 2) : (1 : K) + 1 = 0 := by
  rcases eq_zero_or_one_of_card_two hK (1 + 1) with h | h
  · exact h
  · exfalso
    have : (1 : K) = 0 := by
      calc (1 : K) = (1 + 1) - 1 := by ring
        _ = 0 := by rw [h, sub_self]
    exact one_ne_zero this

/-- Over a field with two elements, distinct nonzero vectors are linearly independent. -/
theorem linearIndependent_of_card_two [Finite K] (hK : Nat.card K = 2) {V : Type*}
    [AddCommGroup V] [Module K V] {u w : V} (hu : u ≠ 0) (hw : w ≠ 0) (huw : u ≠ w) :
    LinearIndependent K ![u, w] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  rcases eq_zero_or_one_of_card_two hK s with rfl | rfl <;>
    rcases eq_zero_or_one_of_card_two hK t with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · simp at hst; exact absurd hst hw
  · simp at hst; exact absurd hst hu
  · exfalso
    apply huw
    have h2 := one_add_one_of_card_two hK
    have huw0 : u + w = 0 := by simpa using hst
    have huu : u + u = 0 := by
      rw [← two_smul K u, ← one_add_one_eq_two, h2, zero_smul]
    rw [← neg_eq_of_add_eq_zero_right huw0, neg_eq_of_add_eq_zero_right huu]

/-- `ASL_a(2)` (`= AGL_a(2)`) is `3`-transitive for `a ≥ 3`. -/
theorem ASL_three_trans_of_card_two (hSL : SLTransIndepPairs) [Finite K] (hK : Nat.card K = 2)
    {a : ℕ} (ha : 3 ≤ a) : IsMultiplyPretransitive (ASL K (Fin a → K)) (Fin a → K) 3 := by
  apply three_pretransitive_of
  intro x₁ x₂ x₃ y₁ y₂ y₃ h12 h13 h23 k12 k13 k23
  have hind : ∀ {z₁ z₂ z₃ : Fin a → K}, z₁ ≠ z₂ → z₁ ≠ z₃ → z₂ ≠ z₃ →
      LinearIndependent K ![z₂ - z₁, z₃ - z₁] := by
    intro z₁ z₂ z₃ h12 h13 h23
    exact linearIndependent_of_card_two hK (sub_ne_zero.2 (Ne.symm h12))
      (sub_ne_zero.2 (Ne.symm h13)) (fun h => h23 (sub_left_inj.1 h))
  obtain ⟨g, hg, hg2, hg3⟩ := hSL K a ha _ _ _ _ (hind h12 h13 h23) (hind k12 k13 k23)
  have hgadd := GammaL_add K (Fin a → K) (GLV_le_GammaL K _ (SLV_le_GLV K _ hg))
  have hgsub : ∀ x y, g (x - y) = g x - g y := by
    intro x y
    have := hgadd (x - y) y
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  refine ⟨Equiv.addRight (y₁ - g x₁) * g, (ASL K (Fin a → K)).mul_mem
    (addRight_mem_affineImage _ _ _) (mem_affineImage_of_mem _ _ hg), ?_, ?_, ?_⟩
  · simp
  · have : g x₂ = (y₂ - y₁) + g x₁ := by rw [← hg2, hgsub, sub_add_cancel]
    simp [this]
  · have : g x₃ = (y₃ - y₁) + g x₁ := by rw [← hg3, hgsub, sub_add_cancel]
    simp [this]

end F2

/-! ### Transport of affine groups along additive bijections -/

section AffineTransport

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

theorem tr_add {ι : V ≃+ W} {S : Subgroup (Perm V)} (hS : ∀ g ∈ S, ∀ x y, g (x + y) = g x + g y) :
    ∀ g ∈ tr ι.toEquiv S, ∀ x y, g (x + y) = g x + g y := by
  intro π hπ x y
  obtain ⟨g, hg, hgπ⟩ := exists_of_mem_tr hπ
  have h : ∀ z, π z = ι (g (ι.symm z)) := by
    intro z
    have := hgπ (ι.symm z)
    simp only [AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv, AddEquiv.apply_symm_apply] at this
    exact this
  rw [h, h, h, map_add, hS g hg, map_add]

theorem tr_affineImage_addEquiv (ι : V ≃+ W) (S : Subgroup (Perm V))
    (hS : ∀ g ∈ S, ∀ x y, g (x + y) = g x + g y) :
    tr ι.toEquiv (affineImage S hS) = affineImage (tr ι.toEquiv S) (tr_add hS) := by
  ext π
  constructor
  · intro hπ
    obtain ⟨g', hg', hgπ⟩ := exists_of_mem_tr hπ
    obtain ⟨g, hg, b, hb⟩ := hg'
    refine ⟨ι.toEquiv.permCongr g, permCongr_mem_tr hg, ι b, fun y => ?_⟩
    have := hgπ (ι.symm y)
    simp only [AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv, AddEquiv.apply_symm_apply] at this
    rw [this, hb, map_add]
    simp
  · rintro ⟨g', hg', b, hb⟩
    rw [mem_tr]
    obtain ⟨g, hg, hgg'⟩ := exists_of_mem_tr hg'
    refine ⟨g, hg, ι.symm b, fun x => ?_⟩
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, AddEquiv.toEquiv_eq_coe,
      AddEquiv.coe_toEquiv_symm, AddEquiv.coe_toEquiv] at hgg' ⊢
    rw [hb, map_add, hgg']
    simp

end AffineTransport

/-! ### The affine case -/

variable {Ω : Type} [Fintype Ω]

theorem card_proj_two {K : Type*} [Field K] [Finite K] :
    Nat.card (ℙ K (Fin 2 → K)) = Nat.card K + 1 := by
  have h := Projectivization.card K (Fin 2 → K)
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin 2), Fintype.card_fin] at h
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  have hq' : Nat.card K ^ 2 - 1 = (Nat.card K + 1) * (Nat.card K - 1) := by
    obtain ⟨r, hr⟩ : ∃ r, Nat.card K = r + 1 := ⟨Nat.card K - 1, by omega⟩
    rw [hr, Nat.add_sub_cancel]
    apply Nat.sub_eq_of_eq_add
    ring
  rw [hq'] at h
  exact (Nat.eq_of_mul_eq_mul_right (by omega) h).symm

/-- **Proposition 4.5, affine case.** -/
theorem prop45_affine (hH : HeringTheorem) (hOG : GammaLOrderBound) (hSL : SLTransIndepPairs)
    (G : Subgroup (Perm Ω)) (haff : IsAffineType G) (h2 : IsMultiplyPretransitive G Ω 2)
    (h3 : ¬ IsMultiplyPretransitive G Ω 3) (hn : 3481 < Fintype.card Ω)
    (hG : Fintype.card Ω ^ 4 < Nat.card G) :
    (∃ (p : ℕ) (_ : Fact p.Prime) (e a : ℕ), 1 ≤ e ∧ FamL G (GaloisField p e) a) ∨
    (∃ (p : ℕ) (_ : Fact p.Prime) (e m : ℕ), 1 ≤ e ∧ FamY G (GaloisField p e) m) := by
  have hne : Nonempty Ω := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨o⟩ := hne
  obtain ⟨p, hp, m, κ, -, hGL, hadd, heq⟩ := affine_coords' G haff o
  have h2H : IsMultiplyPretransitive (tr κ G) (Fin m → ZMod p) 2 :=
    isMultiplyPretransitive_tr κ h2
  obtain ⟨f, a, hf, ha, hfa, ι, hcases⟩ :=
    hH p m (stab0 (tr κ G)) hGL (stab0_transitive_of_two h2H)
  set K := GaloisField p f
  set q := p ^ f with hq
  have hcardK : Nat.card K = q := GaloisField.card p f (by omega)
  have hpp : p.Prime := hp.out
  have hq2 : 2 ≤ q := two_le_q hpp hf
  have hfq : f ≤ q := e_le_q hpp
  let G₀' := tr ι.toEquiv (stab0 (tr κ G))
  have hadd' : ∀ g ∈ G₀', ∀ x y, g (x + y) = g x + g y := tr_add hadd
  -- the family structure in the coordinates `κ` followed by `ι`
  have htrG : tr (κ.trans ι.toEquiv) G = affineImage G₀' hadd' := by
    have h1 := congrArg (tr ι.toEquiv) heq
    rw [tr_affineImage_addEquiv] at h1
    exact (tr_trans κ ι.toEquiv G).symm.trans h1
  have hcardG : Nat.card G = Nat.card (affineImage G₀' hadd') := by
    rw [← htrG, card_tr]
  have hn' : Fintype.card Ω = q ^ a := by
    rw [Fintype.card_congr κ, Fintype.card_fun, ZMod.card, Fintype.card_fin, hq, ← pow_mul, hfa]
  have hcardW : Nat.card (Fin a → K) = q ^ a := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin a), Fintype.card_fin, hcardK]
  have hcard0 : Nat.card G₀' = Nat.card (stab0 (tr κ G)) := card_tr _ _
  have hbound : Nat.card G ≤ q ^ a * Nat.card G₀' := by
    rw [hcardG, ← hcardW]
    exact card_affineImage_le _ _
  rcases hcases with ⟨rfl, hle⟩ | ⟨ha2, hSLle, hle⟩ | ⟨ha4, hev, B, hBa, hBn, hSple, hle⟩ |
      ⟨rfl, rfl, hcG2⟩ | hsmall
  · -- `G₀ ≤ ΓL_1(q)`
    exfalso
    have h1 : Nat.card G₀' ≤ (q - 1) * f := by
      calc Nat.card G₀' ≤ Nat.card (GammaL K (Fin 1 → K)) := Subgroup.card_le_of_le hle
        _ ≤ (∏ i ∈ Finset.range 1, (q ^ 1 - q ^ i)) * f := hOG p f 1 hf
        _ = (q - 1) * f := by simp
    have : Nat.card G ≤ q ^ 4 := by
      calc Nat.card G ≤ q ^ 1 * Nat.card G₀' := hbound
        _ ≤ q * ((q - 1) * f) := by rw [pow_one]; gcongr
        _ ≤ q ^ 4 := order_bound_GL1 hfq (by omega)
    rw [hn', pow_one] at hG
    omega
  · rcases Nat.lt_or_ge a 3 with ha3 | ha3
    · -- `SL_2(q) ⊴ G₀ ≤ ΓL_2(q)`
      exfalso
      obtain rfl : a = 2 := by omega
      have h1 : Nat.card G₀' ≤ (q ^ 2 - 1) * (q ^ 2 - q) * f := by
        calc Nat.card G₀' ≤ Nat.card (GammaL K (Fin 2 → K)) := Subgroup.card_le_of_le hle
          _ ≤ (∏ i ∈ Finset.range 2, (q ^ 2 - q ^ i)) * f := hOG p f 2 hf
          _ = (q ^ 2 - 1) * (q ^ 2 - q) * f := by simp [Finset.prod_range_succ]
      have : Nat.card G ≤ (q ^ 2) ^ 4 := by
        calc Nat.card G ≤ q ^ 2 * Nat.card G₀' := hbound
          _ ≤ q ^ 2 * ((q ^ 2 - 1) * (q ^ 2 - q) * f) := by gcongr
          _ ≤ (q ^ 2) ^ 4 := order_bound_GL2 hfq (by omega)
      rw [hn'] at hG
      omega
    · rcases Nat.lt_or_ge q 3 with hq3 | hq3
      · -- `q = 2`: `G ⊇ AGL_a(2)` would be `3`-transitive
        exfalso
        apply h3
        have hK2 : Nat.card K = 2 := by omega
        have h3A := ASL_three_trans_of_card_two hSL hK2 ha3
        have hASL : ASL K (Fin a → K) ≤ tr (κ.trans ι.toEquiv) G := by
          rw [htrG]
          exact affineImage_mono _ _ hSLle
        have := isMultiplyPretransitive_mono hASL h3A
        exact (isMultiplyPretransitive_tr_iff _).1 this
      · left
        refine ⟨p, hp, f, a, hf, ha3, by rw [hcardK]; exact hq3, κ.trans ι.toEquiv, ?_, ?_⟩
        · rw [htrG]
          exact affineImage_mono _ _ hSLle
        · rw [htrG]
          exact affineImage_mono _ _ hle
  · -- `Sp_a(q) ⊴ G₀ ≤ ΓSp_a(q)`
    right
    refine ⟨p, hp, f, a, hf, ha4, hev, B, hBa, hBn, κ.trans ι.toEquiv, ?_, ?_⟩
    · rw [htrG]
      exact affineImage_mono _ _ hSple
    · rw [htrG]
      exact affineImage_mono _ _ hle
  · -- `G_2(q)' ⊴ G₀`, `q` even
    exfalso
    have : Nat.card G ≤ (q ^ 6) ^ 4 := by
      calc Nat.card G ≤ q ^ 6 * Nat.card G₀' := hbound
        _ ≤ q ^ 6 * (q ^ 6 * (q ^ 6 - 1) * (q ^ 2 - 1) * (q - 1) * f) := by
            rw [hcard0]; gcongr
        _ ≤ (q ^ 6) ^ 4 := order_bound_G2 hfq (by omega)
    rw [hn'] at hG
    omega
  · -- `p^m ≤ 3481`
    exfalso
    have : Fintype.card Ω = p ^ m := by
      rw [Fintype.card_congr κ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    omega

/-! ### The almost simple case -/

variable [DecidableEq Ω]

/-- **Proposition 4.5, almost simple case.** -/
theorem prop45_almostSimple (hL : TwoTransitiveAlmostSimpleList) (hO2 : PGammaL2OrderBound)
    (hHyp : HyperplanePointIso) (G : Subgroup (Perm Ω)) (has : IsAlmostSimple G)
    (h2 : IsMultiplyPretransitive G Ω 2) (h3 : ¬ IsMultiplyPretransitive G Ω 3)
    (hn : 3481 < Fintype.card Ω) (hG : Fintype.card Ω ^ 4 < Nat.card G) :
    (∃ (p : ℕ) (_ : Fact p.Prime) (e d : ℕ), 1 ≤ e ∧ FamP G (GaloisField p e) d) ∨
    (∃ d ε, FamQ G d ε) := by
  rcases hL Ω G h2 has with hgiant | ⟨p, hp, e, d, he, hd, ι, hPSL, hPGL⟩ |
      ⟨p, hp, e, d, he, hd, ι, hPSL, hPGL⟩ | ⟨d, hd, ε, hε, ι, hQ⟩ |
      ⟨p, e, hpp, he, hnU, hU⟩ | ⟨p, e, hpp, he, hnS, hS⟩ | ⟨p, e, hpp, he, hnR, hR⟩ | hsmall
  · exact absurd (isMultiplyPretransitive_of_giant hgiant (by omega)) h3
  · rcases Nat.lt_or_ge d 3 with hd3 | hd3
    · -- `PSL_2(q) ≤ G ≤ PΓL_2(q)`
      exfalso
      obtain rfl : d = 2 := by omega
      set K := GaloisField p e
      have hcardK : Nat.card K = p ^ e := GaloisField.card p e (by omega)
      have hnq : Fintype.card Ω = p ^ e + 1 := by
        rw [← Nat.card_eq_fintype_card, Nat.card_congr ι, card_proj_two, hcardK]
      have : Nat.card G ≤ (p ^ e + 1) ^ 4 := by
        calc Nat.card G = Nat.card (tr ι G) := (card_tr ι G).symm
          _ ≤ Nat.card (PGammaL K (Fin 2 → K)) := Subgroup.card_le_of_le hPGL
          _ ≤ (p ^ e + 1) * p ^ e * (p ^ e - 1) * e := hO2 p e he
          _ ≤ (p ^ e + 1) ^ 4 := order_bound_PGL2 (e_le_q hp.out)
      rw [hnq] at hG
      omega
    · exact Or.inl ⟨p, hp, e, d, he, hd3, ι, hPSL, hPGL⟩
  · -- the action on hyperplanes
    obtain ⟨θ, hθ1, hθ2⟩ := hHyp p e d he hd
    refine Or.inl ⟨p, hp, e, d, he, hd, ι.trans θ, ?_, ?_⟩
    · rw [← tr_trans, ← hθ1]
      exact tr_mono hPSL
    · rw [← tr_trans, ← hθ2]
      exact tr_mono hPGL
  · exact Or.inr ⟨d, ε, hd, hε, ι, hQ⟩
  · exfalso
    have := order_bound_U3 (e_le_q hpp) (two_le_q hpp he)
    rw [hnU] at hG
    omega
  · exfalso
    have := order_bound_Sz (q := p ^ e) (e_le_q hpp)
    rw [hnS] at hG
    omega
  · exfalso
    have := order_bound_Ree (q := p ^ e) (e_le_q hpp)
    rw [hnR] at hG
    omega
  · omega

/-- **Proposition 4.5.** Let `G` be a `2`-transitive group of degree `n > 3481` that is not
`3`-transitive, with `|G| > n^4`. Then `G` belongs to one of the families (P), (L), (Y), (Q), over
`𝔽_q = GaloisField p e`. -/
theorem prop45 (hB : BurnsideTwoTransitive) (hL : TwoTransitiveAlmostSimpleList)
    (hH : HeringTheorem) (hOG : GammaLOrderBound) (hO2 : PGammaL2OrderBound)
    (hHyp : HyperplanePointIso) (hSL : SLTransIndepPairs)
    (G : Subgroup (Perm Ω)) (h2 : IsMultiplyPretransitive G Ω 2)
    (h3 : ¬ IsMultiplyPretransitive G Ω 3) (hn : 3481 < Fintype.card Ω)
    (hG : Fintype.card Ω ^ 4 < Nat.card G) :
    (∃ (p : ℕ) (_ : Fact p.Prime) (e d : ℕ), 1 ≤ e ∧ FamP G (GaloisField p e) d) ∨
    (∃ (p : ℕ) (_ : Fact p.Prime) (e a : ℕ), 1 ≤ e ∧ FamL G (GaloisField p e) a) ∨
    (∃ (p : ℕ) (_ : Fact p.Prime) (e m : ℕ), 1 ≤ e ∧ FamY G (GaloisField p e) m) ∨
    (∃ d ε, FamQ G d ε) := by
  rcases hB Ω G h2 with haff | has
  · rcases prop45_affine hH hOG hSL G haff h2 h3 hn hG with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · rcases prop45_almostSimple hL hO2 hHyp G has h2 h3 hn hG with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))

end GaloisGroups.E2E.Geometry
