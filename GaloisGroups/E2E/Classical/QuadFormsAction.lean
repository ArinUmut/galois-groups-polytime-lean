import Mathlib
import GaloisGroups.E2E.Interface.ClassicalDefs
import GaloisGroups.E2E.Interface.Contracts
import GaloisGroups.E2E.Classical.QuadForms

/-!
# `Sp_{2d}(2)` acting on `Ω^ε` (WP-5; Proposition 4.8 case (Q), inventory D.18)

* `sympPerms d`: the additive bijections of `𝔽₂^d × 𝔽₂^d` preserving `B = stdSympF2 d`;
  `Sp_stdSymp_eq`: this is `Sp(𝔽₂^{2d}, stdSymp)` of the contracts (`x - y = x + y` in `𝔽₂`).
* `omegaAct`: the action `Q ↦ Q ∘ g⁻¹` on `Ω^ε`, a homomorphism with image `Sp2dOmega d ε`
  (`range_omegaAct`).
* `omegaAct_injective`: for `d ≥ 2` the action is faithful. If `g` fixes every form of `Ω^ε`, it
  fixes every difference vector `u` (`Q' = Q + λ_u`, and `B(g u, ·) = B(u, ·)`); the vectors
  `(e_i, 0)`, `(0, e_i)` are differences of two forms of `Ω^ε` (for `Ω^-` this uses a second index
  `j ≠ i`), and they span `V`.
* `card_Sp2dOmega`: `|Sp2dOmega d ε| = |Sp_{2d}(2)|`, the last clause of `QuadFormFacts`.
-/

noncomputable section

namespace GaloisGroups.E2E

open Equiv

variable {d : ℕ}

/-! ### Symplectic permutations of `𝔽₂^{2d}` -/

/-- Additive bijections preserving `stdSympF2 d`. -/
def sympPerms (d : ℕ) : Subgroup (Perm (V2 d)) where
  carrier := {g | (∀ x y, g (x + y) = g x + g y) ∧ ∀ x y, stdSympF2 d (g x) (g y) = stdSympF2 d x y}
  one_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨hga, hgb⟩ ⟨hha, hhb⟩
    exact ⟨fun x y => by simp only [Perm.mul_apply, hha, hga],
      fun x y => by simp only [Perm.mul_apply, hgb, hhb]⟩
  inv_mem' := by
    rintro g ⟨ha, hb⟩
    refine ⟨fun x y => g.injective ?_, fun x y => ?_⟩
    · simp only [ha, perm_apply_inv_self]
    · have := hb (g⁻¹ x) (g⁻¹ y)
      simp only [perm_apply_inv_self] at this
      exact this.symm

theorem zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> rfl

theorem stdSymp_eq_stdSympF2 (x y : V2 d) : stdSymp (ZMod 2) d x y = stdSympF2 d x y := by
  simp only [stdSymp, LinearMap.mk₂_apply, stdSympF2, zmod2_sub_eq_add]

theorem map_zero_of_add {g : Perm (V2 d)} (ha : ∀ x y, g (x + y) = g x + g y) : g 0 = 0 := by
  have h := ha 0 0
  rw [add_zero] at h
  exact add_eq_left.1 h.symm

/-- An additive bijection of `𝔽₂^{2d}` is `𝔽₂`-linear. -/
def linOfAdd (g : Perm (V2 d)) (ha : ∀ x y, g (x + y) = g x + g y) : V2 d ≃ₗ[ZMod 2] V2 d where
  toFun := g
  invFun := g.symm
  map_add' := ha
  map_smul' c x := by
    rcases zmod2_cases c with rfl | rfl
    · show g ((0 : ZMod 2) • x) = (0 : ZMod 2) • g x
      rw [zero_smul, zero_smul, map_zero_of_add ha]
    · show g ((1 : ZMod 2) • x) = (1 : ZMod 2) • g x
      rw [one_smul, one_smul]
  left_inv := g.left_inv
  right_inv := g.right_inv

theorem Sp_stdSymp_eq (d : ℕ) : Sp (ZMod 2) (V2 d) (stdSymp (ZMod 2) d) = sympPerms d := by
  ext g
  constructor
  · rintro ⟨L, hL, rfl⟩
    exact ⟨fun x y => L.map_add x y, fun x y => by
      rw [← stdSymp_eq_stdSympF2, ← stdSymp_eq_stdSympF2]; exact hL x y⟩
  · rintro ⟨ha, hb⟩
    refine ⟨linOfAdd g ha, fun x y => ?_, rfl⟩
    rw [stdSymp_eq_stdSympF2, stdSymp_eq_stdSympF2]
    exact hb x y

/-! ### The action on `Ω^ε` -/

theorem sympPerms_inv_B {g : Perm (V2 d)} (hg : g ∈ sympPerms d) (x y : V2 d) :
    stdSympF2 d (g⁻¹ x) (g⁻¹ y) = stdSympF2 d x y :=
  ((sympPerms d).inv_mem hg).2 x y

theorem zeroCount_comp (Q : V2 d → ZMod 2) (g : Perm (V2 d)) :
    zeroCount (fun x => Q (g x)) = zeroCount Q := by
  rw [zeroCount_eq_card, zeroCount_eq_card]
  exact Fintype.card_congr (Equiv.subtypeEquiv g fun x => Iff.rfl)

/-- `Q ↦ Q ∘ g⁻¹` on `Ω^ε`. -/
def omegaMap (ε : ℤ) (g : sympPerms d) (Q : OmegaEps (stdSympF2 d) d ε) :
    OmegaEps (stdSympF2 d) d ε :=
  ⟨⟨fun x => Q.1.1 ((g : Perm (V2 d))⁻¹ x), fun x y => by
      show Q.1.1 ((g : Perm (V2 d))⁻¹ (x + y)) =
        Q.1.1 ((g : Perm (V2 d))⁻¹ x) + Q.1.1 ((g : Perm (V2 d))⁻¹ y) + stdSympF2 d x y
      rw [((sympPerms d).inv_mem g.2).1, Q.1.2, sympPerms_inv_B g.2]⟩, by
    rw [zeroCount_comp Q.1.1 (g : Perm (V2 d))⁻¹]
    exact Q.2⟩

/-- The action of `Sp_{2d}(2)` on `Ω^ε`. -/
def omegaAct (d : ℕ) (ε : ℤ) : sympPerms d →* Perm (OmegaEps (stdSympF2 d) d ε) where
  toFun g :=
    { toFun := omegaMap ε g
      invFun := omegaMap ε g⁻¹
      left_inv := fun Q => Subtype.ext (Subtype.ext (funext fun x => by
        change Q.1.1 ((g : Perm (V2 d))⁻¹ (((g⁻¹ : sympPerms d) : Perm (V2 d))⁻¹ x)) = Q.1.1 x
        rw [Subgroup.coe_inv, inv_inv, perm_inv_apply_self]))
      right_inv := fun Q => Subtype.ext (Subtype.ext (funext fun x => by
        change Q.1.1 (((g⁻¹ : sympPerms d) : Perm (V2 d))⁻¹ ((g : Perm (V2 d))⁻¹ x)) = Q.1.1 x
        rw [Subgroup.coe_inv, inv_inv, perm_apply_inv_self])) }
  map_one' := Equiv.ext fun Q => Subtype.ext (Subtype.ext rfl)
  map_mul' g h := Equiv.ext fun Q => Subtype.ext (Subtype.ext (funext fun x => by
    change Q.1.1 (((g : Perm (V2 d)) * h)⁻¹ x) = Q.1.1 ((h : Perm (V2 d))⁻¹ ((g : Perm (V2 d))⁻¹ x))
    rw [mul_inv_rev, Perm.mul_apply]))

theorem omegaAct_apply (ε : ℤ) (g : sympPerms d) (Q : OmegaEps (stdSympF2 d) d ε) (x : V2 d) :
    (omegaAct d ε g Q).1.1 x = Q.1.1 ((g : Perm (V2 d))⁻¹ x) :=
  rfl

theorem range_omegaAct (ε : ℤ) : (omegaAct d ε).range = Sp2dOmega d ε := by
  ext π
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, g.2.1, g.2.2, fun Q x => rfl⟩
  · rintro ⟨g, ha, hb, h⟩
    exact ⟨⟨g, ha, hb⟩, Equiv.ext fun Q => Subtype.ext (Subtype.ext (funext fun x => (h Q x).symm))⟩

/-! ### Faithfulness -/

theorem formOf_mem (hd : 1 ≤ d) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (w : V2 d)
    (hw : Q0 d w = if ε = 1 then 0 else 1) :
    (zeroCount (formOf w).1 : ℤ) = 2 ^ (2 * d - 1) + ε * 2 ^ (d - 1) := by
  rw [zeroCount_formOf_int hd]
  rcases hε with rfl | rfl
  · rw [if_pos rfl] at hw; rw [if_pos hw]
  · rw [if_neg (by decide)] at hw; rw [hw, if_neg (by decide)]

/-- A symplectic `g` acting trivially on `Ω^ε` fixes every difference of two forms of `Ω^ε`. -/
theorem fix_of_trivial {ε : ℤ} {g : sympPerms d} (hg : omegaAct d ε g = 1)
    (Q Q' : OmegaEps (stdSympF2 d) d ε) {u : V2 d}
    (hu : ∀ x, Q'.1.1 x = Q.1.1 x + stdSympF2 d u x) : (g : Perm (V2 d)) u = u := by
  have hfix : ∀ (R : OmegaEps (stdSympF2 d) d ε) x, R.1.1 ((g : Perm (V2 d))⁻¹ x) = R.1.1 x :=
    fun R x => by
      have := congrArg (fun π : Perm (OmegaEps (stdSympF2 d) d ε) => (π R).1.1 x) hg
      exact this
  apply B_nondeg
  intro x
  have h1 := hfix Q' x
  rw [hu, hu, hfix Q x, add_left_cancel_iff] at h1
  -- `B u (g⁻¹ x) = B u x`, and `B (g u) x = B u (g⁻¹ x)`
  have h2 := g.2.2 u ((g : Perm (V2 d))⁻¹ x)
  rw [perm_apply_inv_self] at h2
  rw [h2, h1]

theorem Q0_single_left (i : Fin d) : Q0 d (Pi.single i 1, 0) = 0 := by simp [Q0]

theorem Q0_single_right (i : Fin d) : Q0 d (0, Pi.single i 1) = 0 := by simp [Q0]

theorem Q0_diag (j : Fin d) : Q0 d (Pi.single j 1, Pi.single j 1) = 1 := by
  simp [Q0, Pi.single_apply]

theorem Q0_diag_left {i j : Fin d} (hij : i ≠ j) :
    Q0 d (Pi.single j 1 + Pi.single i 1, Pi.single j 1) = 1 := by
  simp [Q0, Pi.single_apply, add_mul, Finset.sum_add_distrib, hij, Ne.symm hij]

theorem Q0_diag_right {i j : Fin d} (hij : i ≠ j) :
    Q0 d (Pi.single j 1, Pi.single j 1 + Pi.single i 1) = 1 := by
  simp [Q0, Pi.single_apply, mul_add, Finset.sum_add_distrib, hij, Ne.symm hij]

/-- `formOf w' = formOf w + λ_{w' - w}`. -/
theorem formOf_diff (w w' x : V2 d) :
    (formOf w').1 x = (formOf w).1 x + stdSympF2 d (w' - w) x := by
  change Q0 d x + stdSympF2 d w' x = Q0 d x + stdSympF2 d w x + stdSympF2 d (w' - w) x
  have : w' = w + (w' - w) := by abel
  conv_lhs => rw [this, B_add_left]
  ring

/-- **Faithfulness** (`d ≥ 2`). -/
theorem omegaAct_injective (hd : 2 ≤ d) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    Function.Injective (omegaAct d ε) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have hd1 : 1 ≤ d := by omega
  let δ : ZMod 2 := if ε = 1 then 0 else 1
  let mk : ∀ w : V2 d, Q0 d w = δ → OmegaEps (stdSympF2 d) d ε := fun w hw =>
    ⟨formOf w, formOf_mem hd1 ε hε w hw⟩
  have hdiff : ∀ w w' (hw : Q0 d w = δ) (hw' : Q0 d w' = δ),
      (g : Perm (V2 d)) (w' - w) = w' - w := fun w w' hw hw' =>
    fix_of_trivial hg (mk w hw) (mk w' hw') (formOf_diff w w')
  -- the basis vectors are fixed
  have hbasis : ∀ i : Fin d, (g : Perm (V2 d)) (Pi.single i 1, 0) = (Pi.single i 1, 0) ∧
      (g : Perm (V2 d)) (0, Pi.single i 1) = (0, Pi.single i 1) := fun i => by
    rcases hε with rfl | rfl
    · have h0 : Q0 d 0 = δ := by simp [δ, Q0]
      have e1 := hdiff 0 (Pi.single i 1, 0) h0 (by simp [δ, Q0_single_left])
      have e2 := hdiff 0 (0, Pi.single i 1) h0 (by simp [δ, Q0_single_right])
      rw [sub_zero] at e1 e2
      exact ⟨e1, e2⟩
    · obtain ⟨j, hij⟩ : ∃ j : Fin d, i ≠ j := by
        by_cases h : (i : ℕ) = 0
        · exact ⟨⟨1, by omega⟩, fun e => by simp [Fin.ext_iff, h] at e⟩
        · exact ⟨⟨0, by omega⟩, fun e => h (by simp [Fin.ext_iff] at e; exact e)⟩
      have hδ : δ = 1 := by simp [δ]
      have hw : Q0 d (Pi.single j 1, Pi.single j 1) = δ := by rw [hδ, Q0_diag]
      have e1 := hdiff _ _ hw (by rw [hδ, Q0_diag_left hij])
      have e2 := hdiff _ _ hw (by rw [hδ, Q0_diag_right hij])
      have s1 : ((Pi.single j 1 + Pi.single i 1, Pi.single j 1) : V2 d) -
          (Pi.single j 1, Pi.single j 1) = (Pi.single i 1, 0) := by
        ext k <;> simp
      have s2 : ((Pi.single j 1, Pi.single j 1 + Pi.single i 1) : V2 d) -
          (Pi.single j 1, Pi.single j 1) = (0, Pi.single i 1) := by
        ext k <;> simp
      rw [s1] at e1
      rw [s2] at e2
      exact ⟨e1, e2⟩
  -- hence `g = 1`
  have hadd := g.2.1
  have hsmul : ∀ (c : ZMod 2) x, (g : Perm (V2 d)) (c • x) = c • (g : Perm (V2 d)) x :=
    (linOfAdd (g : Perm (V2 d)) hadd).map_smul
  apply Subtype.ext
  refine Equiv.ext fun x => ?_
  have hx : x = ∑ i, (x.1 i • ((Pi.single i 1 : Fin d → ZMod 2), (0 : Fin d → ZMod 2)) +
      x.2 i • ((0 : Fin d → ZMod 2), (Pi.single i 1 : Fin d → ZMod 2))) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
      exact pi_eq_sum_univ' x.1
    · rw [Prod.snd_sum]
      simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add]
      exact pi_eq_sum_univ' x.2
  have hL : ∀ y, (g : Perm (V2 d)) y = linOfAdd (g : Perm (V2 d)) hadd y := fun _ => rfl
  change (g : Perm (V2 d)) x = x
  rw [hL, hx, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, map_smul, map_smul, ← hL, ← hL, (hbasis i).1, (hbasis i).2]

/-- **`|Sp2dOmega d ε| = |Sp_{2d}(2)|`** (`d ≥ 2`, `ε = ±1`). -/
theorem card_Sp2dOmega (hd : 2 ≤ d) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    Nat.card (Sp2dOmega d ε) = Nat.card (Sp (ZMod 2) (V2 d) (stdSymp (ZMod 2) d)) := by
  rw [Sp_stdSymp_eq, ← range_omegaAct]
  exact Nat.card_congr (MonoidHom.ofInjective (omegaAct_injective hd ε hε)).toEquiv.symm

/-- **The contract `QuadFormFacts`.** -/
theorem quadFormFacts_proof (d : ℕ) (hd : 1 ≤ d) :
    Nat.card (OmegaEps (stdSympF2 d) d 1) = 2 ^ (d - 1) * (2 ^ d + 1) ∧
    Nat.card (OmegaEps (stdSympF2 d) d (-1)) = 2 ^ (d - 1) * (2 ^ d - 1) ∧
    (2 ≤ d → ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
      Nat.card (Sp2dOmega d ε) = Nat.card (Sp (ZMod 2) _ (stdSymp (ZMod 2) d))) :=
  ⟨card_omegaPlus hd, card_omegaMinus hd, fun h2 ε hε => card_Sp2dOmega h2 ε hε⟩

theorem quadFormFacts : QuadFormFacts := fun d hd => quadFormFacts_proof d hd

end GaloisGroups.E2E

end
