import Mathlib
import GaloisGroups.E2E.TowersField.Levels
import GaloisGroups.E2E.Towers.ThetaChars

/-!
# Theorem 6.2 (a) and the Kummer generators of Theorem 6.2 (b) for a concrete tower

* `thm62a_tower`: if `G_j = W_j` and `R_{j+1} ≠ 0`, then `R_{j+1} = V_{j*}` with `j* = dim R_{j+1} ≥ 1`
  and `|G_{j+1}| = |W_j| · 2^(2^j - j*)` (Lemma U through `eq_Vspan_finrank_of_ne_bot`).
* `flipBit g i x`: the flip of `g` at the node `x` of depth `i` (which child the `0`-child of `x` is
  sent to); `flipBit_eq_coordData` identifies it with the coordinate data `coordData` of the towers
  package for the action on the leaves of any depth `n > i`.
* `apply_sqrtConj`: `g(√δ'_x) = ± √δ'_{g·x}`, the sign being `(-1)^{flipBit g i x}`.
* `thetaZ i Z = ∏_{x ∈ Z} σ_x(δ_i)` for a set `Z` of nodes of depth `i`, its square root
  `sqrtThetaZ`, and `kummer_thetaZ`: for `g` stabilizing `Z`,
  `g(√θ_Z) = (-1)^{Σ_{x∈Z} flipBit g i x} √θ_Z`. So `θ_Z` is the Kummer generator of the parity of
  the flips of level `i` at the nodes of `Z`; it is fixed by every `g` stabilizing `Z`
  (`thetaZ_fixed`), hence lies in `F_S` when `Z` is `H_S`-stable.
-/

namespace GaloisGroups.E2E.TowersField

open IntermediateField Polynomial GaloisGroups

namespace QTower

variable {F L : Type*} [Field F] [CharZero F] [Field L] [Algebra F L] {r : ℕ} (T : QTower F L r)
  [Normal F L] [FiniteDimensional F L] [IsGalois F L]

/-! ### Theorem 6.2 (a) -/

theorem relMod_invariant (j : ℕ) (hj : j < r) (g : L ≃ₐ[F] L) {f : (Fin j → ZMod 2) → ZMod 2}
    (hf : f ∈ T.relMod j hj) : (fun x => f (T.wperm hj.le g x)) ∈ T.relMod j hj := by
  letI := T.lcAction hj.le
  have h := permAct_mem_relationModule (G := T.Lc j ≃ₐ[F] T.Lc j) (T.conj j hj)
    (T.conj_ne_zero j hj) (fun h x => T.conj_equivariant j hj h x)
    (AlgEquiv.restrictNormalHom (T.Lc j) g⁻¹) hf
  have he : permAct (AlgEquiv.restrictNormalHom (T.Lc j) g⁻¹) f =
      fun x => f (T.wperm hj.le g x) := by
    funext x
    simp only [permAct, ← map_inv, inv_inv]
    show f ((T.lcAction hj.le).smul _ x) = _
    rw [lcAction_smul, galLcEquiv_restrict]
  rw [he] at h
  exact h

/-- **Theorem 6.2 (a) for the tower.** If `G_j = W_j` and `R_{j+1} ≠ 0`, then `R_{j+1}` is the
member `V_{j*}` of the composition series of Lemma U, `j* = dim R_{j+1} ≥ 1`, and
`|G_{j+1}| = |W_j| 2^(2^j - j*)`. -/
theorem thm62a_tower (j : ℕ) (hj : j < r) (hmax : T.IsMaximalLevel j)
    (hne : T.relMod j hj ≠ ⊥) :
    1 ≤ Module.finrank (ZMod 2) (T.relMod j hj) ∧
      T.relMod j hj = Vspan j (Module.finrank (ZMod 2) (T.relMod j hj)) ∧
      Module.finrank F (T.Lc (j + 1)) =
        Nat.card (wreathW j) * 2 ^ (2 ^ j - Module.finrank (ZMod 2) (T.relMod j hj)) := by
  obtain ⟨hjr, hW⟩ := hmax
  have hinv : ∀ w ∈ wreathW j, ∀ f ∈ T.relMod j hj, (fun x => f (w x)) ∈ T.relMod j hj := by
    intro w hw f hf
    rw [← hW] at hw
    obtain ⟨g, rfl⟩ := hw
    exact T.relMod_invariant j hj g hf
  obtain ⟨h1, h2⟩ := eq_Vspan_finrank_of_ne_bot _ hinv hne
  refine ⟨h1, h2, ?_⟩
  rw [T.finrank_Lc_succ j hj, card_wreathW, ← (T.isMaximalLevel_iff hj.le).1 ⟨hjr, hW⟩]

/-! ### Flips and the Galois action on the square roots -/

theorem res_smul {i j : ℕ} (h : i ≤ j) (g : L ≃ₐ[F] L) (τ : T.K j →ₐ[F] L) :
    T.res h (g • τ) = g • T.res h τ := by
  ext x; rfl

theorem wperm_res {i j : ℕ} (hij : i ≤ j) (hj : j ≤ r) (g : L ≃ₐ[F] L) (τ : T.K j →ₐ[F] L)
    (l : Fin i) :
    T.wperm (hij.trans hj) g (T.labL (hij.trans hj) (T.res hij τ)) l =
      T.wperm hj g (T.labL hj τ) (Fin.castLE hij l) := by
  rw [wperm_labL, wperm_labL, ← res_smul, labL_apply, labL_apply, T.lab_res hij hj]

/-- The flip of `g` at the node `x` of depth `i`: the last coordinate of the image of the
`0`-child of `x`. -/
noncomputable def flipBit (i : ℕ) (hi : i < r) (g : L ≃ₐ[F] L) (x : Fin i → ZMod 2) : ZMod 2 :=
  T.wperm (Nat.succ_le_of_lt hi) g (Fin.snoc x 0) (Fin.last i)

/-- The chosen root over an embedding is `√δ'` at its label. -/
theorem root_eq_sqrtConj (i : ℕ) (hi : i < r) (ρ : T.K i →ₐ[F] L) :
    T.root i hi ρ = T.sqrtConj i hi (T.labL hi.le ρ) := by
  have h0 : T.lab (Nat.succ_le_of_lt hi) (T.child i hi (T.labL hi.le ρ)) (Fin.last i) = 0 := by
    rw [← labL_apply, child, Equiv.apply_symm_apply, Fin.snoc_last]
  rw [lab_eq_zero_iff] at h0
  rw [sqrtConj]
  have hres : T.res (le_of_lt (Fin.last i).2) (T.child i hi (T.labL hi.le ρ)) = ρ := by
    have := T.res_child i hi (T.labL hi.le ρ)
    rw [Equiv.symm_apply_apply] at this
    exact this
  have hg : T.child i hi (T.labL hi.le ρ) (T.gen (Nat.lt_succ_self i)) =
      T.child i hi (T.labL hi.le ρ) (T.gen (Fin.last i).2) := rfl
  rw [hg, h0, hres]
  rfl

/-- **The Galois action on the square roots of the conjugates.**
`g(√δ'_x) = (-1)^{flipBit g i x} √δ'_{g·x}`. -/
theorem apply_sqrtConj (i : ℕ) (hi : i < r) (g : L ≃ₐ[F] L) (x : Fin i → ZMod 2) :
    g (T.sqrtConj i hi x) =
      ((signOf (T.flipBit i hi g x) : ℤ) : L) * T.sqrtConj i hi (T.wperm hi.le g x) := by
  set σ := g • T.child i hi x with hσ
  have hval : g (T.sqrtConj i hi x) = σ (T.gen (Nat.lt_succ_self i)) := rfl
  have hres : T.res (Nat.le_succ i) σ = (T.labL hi.le).symm (T.wperm hi.le g x) := by
    rw [hσ, res_smul, res_child]
    apply (T.labL hi.le).injective
    rw [Equiv.apply_symm_apply, wperm_apply]
  have hroot : T.root i hi (T.res (Nat.le_succ i) σ) = T.sqrtConj i hi (T.wperm hi.le g x) := by
    rw [root_eq_sqrtConj, hres, Equiv.apply_symm_apply]
  have hflip : T.flipBit i hi g x = T.lab (Nat.succ_le_of_lt hi) σ (Fin.last i) := by
    rw [flipBit, ← labL_apply, hσ, ← wperm_labL, child, Equiv.apply_symm_apply]
  rw [hval]
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h01 (T.flipBit i hi g x) with h | h
  · rw [h, signOf_zero]
    rw [h] at hflip
    have := (T.lab_eq_zero_iff (Nat.succ_le_of_lt hi) σ (Fin.last i)).1 hflip.symm
    simp only [Units.val_one, Int.cast_one, one_mul]
    rw [← hroot]
    exact this
  · rw [h, signOf_one]
    rw [h] at hflip
    have hne : ¬ σ (T.gen (Fin.last i).2) =
        T.root i hi (T.res (le_of_lt (Fin.last i).2) σ) := by
      intro e
      have := (T.lab_eq_zero_iff (Nat.succ_le_of_lt hi) σ (Fin.last i)).2 e
      rw [← hflip] at this
      exact one_ne_zero this
    have := (T.gen_eq_root_or_neg (Nat.lt_succ_self i) hi σ).resolve_left hne
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
    rw [← hroot]
    exact this

/-! ### The Kummer generators `θ_Z` -/

/-- `θ_Z = ∏_{x ∈ Z} σ_x(δ_i)`. -/
noncomputable def thetaZ (i : ℕ) (hi : i < r) (Z : Finset (Fin i → ZMod 2)) : L :=
  ∏ x ∈ Z, (T.conj i hi x : L)

/-- `√θ_Z = ∏_{x ∈ Z} √δ'_x`. -/
noncomputable def sqrtThetaZ (i : ℕ) (hi : i < r) (Z : Finset (Fin i → ZMod 2)) : L :=
  ∏ x ∈ Z, T.sqrtConj i hi x

theorem sqrtThetaZ_sq (i : ℕ) (hi : i < r) (Z : Finset (Fin i → ZMod 2)) :
    T.sqrtThetaZ i hi Z ^ 2 = T.thetaZ i hi Z := by
  rw [sqrtThetaZ, thetaZ, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [T.sqrtConj_sq]
  rfl

theorem sqrtThetaZ_ne_zero (i : ℕ) (hi : i < r) (Z : Finset (Fin i → ZMod 2)) :
    T.sqrtThetaZ i hi Z ≠ 0 := by
  intro h
  have h2 := T.sqrtThetaZ_sq i hi Z
  rw [h, zero_pow two_ne_zero] at h2
  have : T.thetaZ i hi Z ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => by
    have := T.conj_ne_zero i hi x
    exact fun e => this (Subtype.val_injective e)
  exact this h2.symm

/-- **Kummer character of `θ_Z`.** If `g` maps the node set `Z` onto itself,
`g(√θ_Z) = (-1)^{Σ_{x∈Z} flipBit g i x} √θ_Z`: `θ_Z` is the Kummer generator of the parity of the
flips of level `i` at the nodes of `Z`. -/
theorem kummer_thetaZ (i : ℕ) (hi : i < r) (Z : Finset (Fin i → ZMod 2)) (g : L ≃ₐ[F] L)
    (hZ : ∀ x ∈ Z, T.wperm hi.le g x ∈ Z) :
    g (T.sqrtThetaZ i hi Z) =
      ((signOf (∑ x ∈ Z, T.flipBit i hi g x) : ℤ) : L) * T.sqrtThetaZ i hi Z := by
  rw [sqrtThetaZ, map_prod]
  simp_rw [T.apply_sqrtConj i hi g]
  rw [Finset.prod_mul_distrib]
  congr 1
  · clear hZ
    induction Z using Finset.induction_on with
    | empty => simp [signOf_zero]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, signOf_add, Units.val_mul, Int.cast_mul, ih]
  · have hinj : Set.InjOn (T.wperm hi.le g) Z := fun a _ b _ h => (T.wperm hi.le g).injective h
    have himg : Z.image (T.wperm hi.le g) = Z := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact hZ x hx
      · rw [Finset.card_image_of_injective _ (T.wperm hi.le g).injective]
    conv_rhs => rw [← himg]
    rw [Finset.prod_image fun a ha b hb h => hinj ha hb h]

/-- `θ_Z` is fixed by every `g` stabilizing `Z`; so `θ_Z ∈ F_S` when `Z` is `H_S`-stable. -/
theorem thetaZ_fixed (i : ℕ) (hi : i < r) (Z : Finset (Fin i → ZMod 2)) (g : L ≃ₐ[F] L)
    (hZ : ∀ x ∈ Z, T.wperm hi.le g x ∈ Z) : g (T.thetaZ i hi Z) = T.thetaZ i hi Z := by
  rw [← T.sqrtThetaZ_sq, map_pow, T.kummer_thetaZ i hi Z g hZ, mul_pow]
  have : (((signOf (∑ x ∈ Z, T.flipBit i hi g x) : ℤ) : L)) ^ 2 = 1 := by
    rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one]
  rw [this, one_mul]

theorem thetaZ_mem_fixedField (i : ℕ) (hi : i < r) (Z : Finset (Fin i → ZMod 2))
    (H : Subgroup (L ≃ₐ[F] L)) (hZ : ∀ g ∈ H, ∀ x ∈ Z, T.wperm hi.le g x ∈ Z) :
    T.thetaZ i hi Z ∈ fixedField H := by
  rw [mem_fixedField_iff]
  exact fun g hg => T.thetaZ_fixed i hi Z g (hZ g hg)

end QTower

end GaloisGroups.E2E.TowersField
