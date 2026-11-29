import Mathlib
import GaloisGroups.QuadraticForms
import GaloisGroups.E2E.Interface.ClassicalDefs

/-!
# Quadratic forms over `𝔽₂` for family (Q) (WP-5; Proposition 4.8, inventory D.18)

`V = 𝔽₂^d × 𝔽₂^d` with the standard alternating form `B = stdSympF2 d` of WP-0, and the hyperbolic
form `Q₀(x) = Σ_i x₁ᵢ x₂ᵢ`, which polarizes to `B`. Extending the repository's `QuadForm2`:

* `formOf v = Q₀ + λ_v` (`λ_v = B(v, ·)`), and `formOf` is a bijection `V ≃ QFormsOver B`
  (`formOf_injective`, `formOf_surjective`, `formEquiv`): the forms polarizing to `B` are exactly
  the `Q₀ + λ_v`.
* `zeroCount_formOf`: `Q₀ + λ_v` has as many zeros as `Q₀` has points with value `Q₀(v)`
  (the repository's `QuadForm2.card_zeros_shift`).
* `card_Q0_zero`, `card_Q0_one`: `Q₀` has `2^{2d-1} + 2^{d-1}` zeros and `2^{2d-1} - 2^{d-1}` ones
  (`sum_chi_Q0`: the character sum `Σ (-1)^{Q₀(x)} = 2^d` factorizes over the coordinates).
* `card_omegaPlus`, `card_omegaMinus`: `|Ω^+| = 2^{d-1}(2^d + 1)`, `|Ω^-| = 2^{d-1}(2^d - 1)`.
-/

noncomputable section

namespace GaloisGroups.E2E

open Equiv

/-- `𝔽₂^d × 𝔽₂^d`. -/
abbrev V2 (d : ℕ) := (Fin d → ZMod 2) × (Fin d → ZMod 2)

variable {d : ℕ}

/-- The hyperbolic quadratic form `Q₀(x) = Σ_i x₁ᵢ x₂ᵢ`. -/
def Q0 (d : ℕ) (x : V2 d) : ZMod 2 := ∑ i, x.1 i * x.2 i

theorem two_eq_zero_zmod2 : (2 : ZMod 2) = 0 := rfl

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem zmod2_ne_zero_iff (a : ZMod 2) : ¬ a = 0 ↔ a = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> decide

theorem B_add_left (x y z : V2 d) :
    stdSympF2 d (x + y) z = stdSympF2 d x z + stdSympF2 d y z := by
  simp only [stdSympF2, Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem B_add_right (x y z : V2 d) :
    stdSympF2 d x (y + z) = stdSympF2 d x y + stdSympF2 d x z := by
  simp only [stdSympF2, Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem B_self (x : V2 d) : stdSympF2 d x x = 0 := by
  simp only [stdSympF2]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : x.1 i * x.2 i + x.2 i * x.1 i = 2 * (x.1 i * x.2 i) := by ring
  rw [this, two_eq_zero_zmod2, zero_mul]

theorem Q0_polar (x y : V2 d) : Q0 d (x + y) = Q0 d x + Q0 d y + stdSympF2 d x y := by
  simp only [Q0, stdSympF2, Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `Q₀` with its polarization `B`, as a `QuadForm2` of the repository. -/
def qf0 (d : ℕ) : QuadForm2 (V2 d) where
  Q := Q0 d
  B := stdSympF2 d
  polar := Q0_polar
  B_add_left := B_add_left
  B_add_right := B_add_right
  B_self := B_self

/-- The form `Q₀ + λ_v`. -/
def formOf (v : V2 d) : QFormsOver (stdSympF2 d) :=
  ⟨fun x => Q0 d x + stdSympF2 d v x, fun x y => by
    show Q0 d (x + y) + stdSympF2 d v (x + y) =
      Q0 d x + stdSympF2 d v x + (Q0 d y + stdSympF2 d v y) + stdSympF2 d x y
    rw [Q0_polar, B_add_right]
    ring⟩

theorem formOf_apply (v x : V2 d) : (formOf v).1 x = Q0 d x + stdSympF2 d v x := rfl

/-- `B(v, (e_i, 0)) = v₂ᵢ` and `B(v, (0, e_i)) = v₁ᵢ`. -/
theorem B_single_left (v : V2 d) (i : Fin d) :
    stdSympF2 d v (Pi.single i 1, 0) = v.2 i := by
  simp [stdSympF2, Pi.single_apply]

theorem B_single_right (v : V2 d) (i : Fin d) :
    stdSympF2 d v (0, Pi.single i 1) = v.1 i := by
  simp [stdSympF2, Pi.single_apply]

/-- `B` is nondegenerate. -/
theorem B_nondeg {v w : V2 d} (h : ∀ x, stdSympF2 d v x = stdSympF2 d w x) : v = w := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · rw [← B_single_right, ← B_single_right, h]
  · rw [← B_single_left, ← B_single_left, h]

theorem formOf_injective : Function.Injective (formOf (d := d)) := by
  intro v w h
  apply B_nondeg
  intro x
  have := congrArg (fun Q : QFormsOver (stdSympF2 d) => Q.1 x) h
  simp only [formOf_apply, add_right_inj] at this
  exact this

/-- The decomposition `x = Σ_i (x₁ᵢ (e_i, 0) + x₂ᵢ (0, e_i))`. -/
theorem V2_decomp (x : V2 d) :
    x = ∑ i, (x.1 i • ((Pi.single i 1 : Fin d → ZMod 2), (0 : Fin d → ZMod 2)) +
      x.2 i • ((0 : Fin d → ZMod 2), (Pi.single i 1 : Fin d → ZMod 2))) := by
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
    exact pi_eq_sum_univ' x.1
  · rw [Prod.snd_sum]
    simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add]
    exact pi_eq_sum_univ' x.2

/-- Every form polarizing to `B` is `Q₀ + λ_v`. -/
theorem formOf_surjective : Function.Surjective (formOf (d := d)) := by
  rintro ⟨Q, hQ⟩
  have h0 : Q 0 = 0 := by
    have h := hQ 0 0
    simp only [add_zero, B_self] at h
    have h' := congrArg (· - Q 0) h
    simpa using h'.symm
  -- `ℓ = Q - Q₀` is additive
  let ℓ : V2 d →+ ZMod 2 :=
    { toFun := fun x => Q x - Q0 d x
      map_zero' := by
        show Q 0 - Q0 d 0 = 0
        simp [h0, Q0]
      map_add' := fun x y => by
        show Q (x + y) - Q0 d (x + y) = (Q x - Q0 d x) + (Q y - Q0 d y)
        rw [hQ, Q0_polar]
        ring }
  let L := ℓ.toZModLinearMap 2
  let v : V2 d := (fun i => ℓ (0, Pi.single i 1), fun i => ℓ (Pi.single i 1, 0))
  refine ⟨v, Subtype.ext (funext fun x => ?_)⟩
  change Q0 d x + stdSympF2 d v x = Q x
  have hℓ : ℓ x = stdSympF2 d v x := by
    have hLx : ℓ x = L x := rfl
    rw [hLx, V2_decomp x, map_sum]
    simp only [map_add, map_smul, smul_eq_mul]
    rw [← V2_decomp x]
    simp only [stdSympF2, v]
    exact Finset.sum_congr rfl fun i _ => by
      change x.1 i * ℓ (Pi.single i 1, 0) + x.2 i * ℓ (0, Pi.single i 1) = _
      ring
  have : ℓ x = Q x - Q0 d x := rfl
  rw [← hℓ, this]
  ring

/-- **The forms polarizing to `B` are the `Q₀ + λ_v`**, bijectively. -/
def formEquiv (d : ℕ) : V2 d ≃ QFormsOver (stdSympF2 d) :=
  Equiv.ofBijective formOf ⟨formOf_injective, formOf_surjective⟩

theorem zeroCount_eq_card (Q : V2 d → ZMod 2) :
    zeroCount Q = Fintype.card {x // Q x = 0} := by
  rw [zeroCount, Fintype.card_subtype]

/-- **Zeros of `Q₀ + λ_v`** (Arf invariant shift by `Q₀(v)`). -/
theorem zeroCount_formOf (v : V2 d) :
    zeroCount (formOf v).1 = Fintype.card {y : V2 d // Q0 d y = Q0 d v} := by
  rw [zeroCount_eq_card]
  exact (qf0 d).card_zeros_shift v

/-! ### Counting the zeros of `Q₀` -/

/-- `χ(a) = (-1)^a` on `𝔽₂`. -/
def chi (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

theorem chi_add (a b : ZMod 2) : chi (a + b) = chi a * chi b := by
  fin_cases a <;> fin_cases b <;> rfl

theorem chi_eq (a : ZMod 2) :
    chi a = (if a = 0 then 1 else 0) - (if a = 1 then 1 else 0) := by
  fin_cases a <;> rfl

theorem chi_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]

theorem sum_chi_Q0 (d : ℕ) : ∑ x : V2 d, chi (Q0 d x) = 2 ^ d := by
  let e := Equiv.arrowProdEquivProdArrow (Fin d) (fun _ => ZMod 2) (fun _ => ZMod 2)
  rw [← e.sum_comp]
  have hf : ∀ f : Fin d → ZMod 2 × ZMod 2,
      chi (Q0 d (e f)) = ∏ i, chi ((f i).1 * (f i).2) := fun f => by
    rw [Q0, chi_sum]
    rfl
  rw [Finset.sum_congr rfl fun f _ => hf f,
    ← Fintype.prod_sum (fun (_ : Fin d) (p : ZMod 2 × ZMod 2) => chi (p.1 * p.2))]
  have : ∑ p : ZMod 2 × ZMod 2, chi (p.1 * p.2) = 2 := by decide
  rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem card_V2 (d : ℕ) : Fintype.card (V2 d) = 4 ^ d := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← mul_pow]
  norm_num

theorem card_Q0_sum (d : ℕ) :
    Fintype.card {x : V2 d // Q0 d x = 0} + Fintype.card {x : V2 d // Q0 d x = 1} = 4 ^ d := by
  rw [← card_V2, ← Fintype.card_sum]
  exact Fintype.card_congr ((Equiv.sumCongr (Equiv.refl _)
    (Equiv.subtypeEquivRight fun x => zmod2_ne_zero_iff (Q0 d x)).symm).trans
      (Equiv.sumCompl fun x : V2 d => Q0 d x = 0))

theorem card_Q0_diff (d : ℕ) :
    (Fintype.card {x : V2 d // Q0 d x = 0} : ℤ) - Fintype.card {x : V2 d // Q0 d x = 1} =
      2 ^ d := by
  rw [← sum_chi_Q0, Fintype.card_subtype, Fintype.card_subtype,
    Finset.sum_congr rfl fun x _ => chi_eq (Q0 d x), Finset.sum_sub_distrib, Finset.sum_boole,
    Finset.sum_boole]

theorem two_pow_pred (hd : 1 ≤ d) : (2 : ℤ) ^ d = 2 * 2 ^ (d - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  ring

theorem four_pow_pred (hd : 1 ≤ d) : (4 : ℤ) ^ d = 2 * 2 ^ (2 * d - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
  ring

/-- **`#{Q₀ = 0} = 2^{2d-1} + 2^{d-1}`**, `d ≥ 1`. -/
theorem card_Q0_zero (hd : 1 ≤ d) :
    (Fintype.card {x : V2 d // Q0 d x = 0} : ℤ) = 2 ^ (2 * d - 1) + 2 ^ (d - 1) := by
  have h1 : (Fintype.card {x : V2 d // Q0 d x = 0} : ℤ) +
      Fintype.card {x : V2 d // Q0 d x = 1} = 4 ^ d := by exact_mod_cast card_Q0_sum d
  have h2 := card_Q0_diff d
  rw [four_pow_pred hd] at h1
  rw [two_pow_pred hd] at h2
  linarith

/-- **`#{Q₀ = 1} = 2^{2d-1} - 2^{d-1}`**, `d ≥ 1`. -/
theorem card_Q0_one (hd : 1 ≤ d) :
    (Fintype.card {x : V2 d // Q0 d x = 1} : ℤ) = 2 ^ (2 * d - 1) - 2 ^ (d - 1) := by
  have h2 := card_Q0_diff d
  rw [card_Q0_zero hd, two_pow_pred hd] at h2
  linarith

/-! ### `|Ω^±|` -/

theorem zeroCount_formOf_int (hd : 1 ≤ d) (v : V2 d) :
    (zeroCount (formOf v).1 : ℤ) =
      2 ^ (2 * d - 1) + (if Q0 d v = 0 then 1 else -1) * 2 ^ (d - 1) := by
  rw [zeroCount_formOf]
  rcases zmod2_cases (Q0 d v) with h | h
  · simp only [h, ↓reduceIte, one_mul]
    exact card_Q0_zero hd
  · simp only [h, if_neg (by decide : ¬ (1 : ZMod 2) = 0), neg_one_mul]
    rw [card_Q0_one hd]
    ring

theorem two_pow_pos_int (n : ℕ) : (0 : ℤ) < 2 ^ n := by positivity

/-- `Ω^+ ≃ {v : Q₀(v) = 0}`. -/
def omegaPlusEquiv (hd : 1 ≤ d) : OmegaEps (stdSympF2 d) d 1 ≃ {v : V2 d // Q0 d v = 0} :=
  { toFun := fun Q => ⟨(formEquiv d).symm Q.1, by
      have h := Q.2
      have hQ : Q.1 = formOf ((formEquiv d).symm Q.1) := ((formEquiv d).apply_symm_apply Q.1).symm
      rw [hQ, zeroCount_formOf_int hd] at h
      by_contra hne
      rw [if_neg hne] at h
      have := two_pow_pos_int (d - 1)
      linarith⟩
    invFun := fun v => ⟨formOf v.1, by rw [zeroCount_formOf_int hd, if_pos v.2]⟩
    left_inv := fun Q => Subtype.ext ((formEquiv d).apply_symm_apply Q.1)
    right_inv := fun v => Subtype.ext ((formEquiv d).symm_apply_apply v.1) }

/-- `Ω^- ≃ {v : Q₀(v) = 1}`. -/
def omegaMinusEquiv (hd : 1 ≤ d) : OmegaEps (stdSympF2 d) d (-1) ≃ {v : V2 d // Q0 d v = 1} :=
  { toFun := fun Q => ⟨(formEquiv d).symm Q.1, by
      have h := Q.2
      have hQ : Q.1 = formOf ((formEquiv d).symm Q.1) := ((formEquiv d).apply_symm_apply Q.1).symm
      rw [hQ, zeroCount_formOf_int hd] at h
      rcases zmod2_cases (Q0 d ((formEquiv d).symm Q.1)) with hv | hv
      · rw [hv, if_pos rfl] at h
        have := two_pow_pos_int (d - 1)
        linarith
      · exact hv⟩
    invFun := fun v => ⟨formOf v.1, by
      rw [zeroCount_formOf_int hd, v.2, if_neg (by decide : ¬ (1 : ZMod 2) = 0)]⟩
    left_inv := fun Q => Subtype.ext ((formEquiv d).apply_symm_apply Q.1)
    right_inv := fun v => Subtype.ext ((formEquiv d).symm_apply_apply v.1) }

/-- **`|Ω^+| = 2^{d-1}(2^d + 1)`**, `d ≥ 1`. -/
theorem card_omegaPlus (hd : 1 ≤ d) :
    Nat.card (OmegaEps (stdSympF2 d) d 1) = 2 ^ (d - 1) * (2 ^ d + 1) := by
  rw [Nat.card_congr (omegaPlusEquiv hd), Nat.card_eq_fintype_card]
  have h := card_Q0_zero hd
  have e := two_pow_pred hd
  have e' : (2 : ℤ) ^ (2 * d - 1) = 2 ^ (d - 1) * 2 ^ d := by
    rw [← pow_add]; congr 1; omega
  zify
  rw [h, e', e]
  ring

/-- **`|Ω^-| = 2^{d-1}(2^d - 1)`**, `d ≥ 1`. -/
theorem card_omegaMinus (hd : 1 ≤ d) :
    Nat.card (OmegaEps (stdSympF2 d) d (-1)) = 2 ^ (d - 1) * (2 ^ d - 1) := by
  rw [Nat.card_congr (omegaMinusEquiv hd), Nat.card_eq_fintype_card]
  have h := card_Q0_one hd
  have e := two_pow_pred hd
  have e' : (2 : ℤ) ^ (2 * d - 1) = 2 ^ (d - 1) * 2 ^ d := by
    rw [← pow_add]; congr 1; omega
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  zify [h1]
  rw [h, e', e]
  ring

end GaloisGroups.E2E

end
