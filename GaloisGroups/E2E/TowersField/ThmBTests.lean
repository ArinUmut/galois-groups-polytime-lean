import Mathlib
import GaloisGroups.E2E.TowersField.ThmBField
import GaloisGroups.TheoremBTests

/-!
# Theorem B (b): the square classes `Θ_F` (plan item G.28)

In the setting of `ThmBField` (`P ⊇ A_m`, splitting field `L_P`), let `w = ∏_{i<j}(β_i − β_j)`, so that
`σ(w) = sgn(σ) w`. For a set `S` of labels and `K = F(β_i : i ∈ S) ⊆ L_P`, every quadratic character of
`Gal(L_P/K)` is trivial or the sign: the even elements fixing `S` are products of `3`-cycles on the
complement of `S`, and a `±1`-valued function multiplicative on them is trivial on `3`-cycles. Hence
(`sq_LP_iff`), for `x ∈ K`:

`x ∈ L_P^{×2} ⟺ x ∈ K^{×2} ∨ w² x ∈ K^{×2}`,

i.e. `Θ_K = K^{×2} ∪ w² K^{×2}` (with `w² = disc`). Used with `S = ∅, {0}, {0,1}` (`ℚ`, `K_1`, `K_2`),
this turns the three tests of Theorem B (b) into square tests in these fields.
-/

namespace GaloisGroups.E2E.TowersField

open Polynomial IntermediateField GaloisGroups GaloisGroups.E2E

section Generic

variable {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E] [IsAlgClosed E]
  (f : F[X]) [Fact ((f.map (algebraMap F E)).Splits)] {n : ℕ} (e : Fin n ≃ f.rootSet E)

local notation "LP" => Core.rootField f E

/-- The permutation of the labels induced by an automorphism. -/
noncomputable def autPerm : (LP ≃ₐ[F] LP) →* Equiv.Perm (Fin n) :=
  @MulAction.toPermHom _ _ _ (autAction f e)

theorem autPerm_apply (φ : LP ≃ₐ[F] LP) (i : Fin n) : autPerm f e φ i = autIdx f e φ i := rfl

theorem autPerm_injective : Function.Injective (autPerm f e) := by
  rw [injective_iff_map_eq_one]
  intro φ hφ
  have hfix : ∀ i, φ (rootLP f e i) = rootLP f e i := fun i => by
    rw [autIdx_spec, ← autPerm_apply, hφ]; rfl
  have hid : (φ : LP →ₐ[F] LP) = AlgHom.id F LP := by
    apply algHom_ext_of_eq_adjoin F (S := Core.rootField f E) (s := f.rootSet E) rfl
    intro x hx
    obtain ⟨i, hi⟩ : ∃ i, (e i : E) = x := ⟨e.symm ⟨x, hx⟩, by simp⟩
    subst hi
    exact hfix i
  ext x
  exact congrArg (fun ψ : LP →ₐ[F] LP => ((ψ x : LP) : E)) hid

/-- `w = ∏_{i<j} (β_i − β_j)`. -/
noncomputable def vdm : LP := ∏ i, ∏ j ∈ Finset.Ioi i, (rootLP f e i - rootLP f e j)

theorem aut_vdm (φ : LP ≃ₐ[F] LP) :
    φ (vdm f e) = ((Equiv.Perm.sign (autPerm f e φ) : ℤ) : LP) * vdm f e := by
  rw [vdm, map_prod]
  simp_rw [map_prod, map_sub, autIdx_spec]
  exact Equiv.Perm.prod_Ioi_comp_eq_sign_mul_prod (autPerm f e φ)
    (f := fun i j => rootLP f e i - rootLP f e j) (fun i j => (neg_sub _ _).symm)

theorem vdm_ne_zero : vdm f e ≠ 0 := by
  rw [vdm, Finset.prod_ne_zero_iff]
  intro i _
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  rw [sub_ne_zero]
  intro h
  exact (ne_of_lt (Finset.mem_Ioi.1 hj)) (rootLP_injective f e h)

variable (S : Finset (Fin n))

/-- `K_S = F(β_i : i ∈ S) ⊆ L_P`. -/
noncomputable abbrev fieldS' : IntermediateField F LP := adjoin F (rootLP f e '' (S : Set (Fin n)))

theorem mem_fixingSubgroup_fieldS' (σ : LP ≃ₐ[F] LP) :
    σ ∈ (fieldS' f e S).fixingSubgroup ↔ ∀ i ∈ S, autPerm f e σ i = i := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h i hi
    apply rootLP_injective f e
    rw [autPerm_apply, ← autIdx_spec]
    exact h _ (subset_adjoin _ _ ⟨i, hi, rfl⟩)
  · intro h x hx
    have hle : fieldS' f e S ≤ fixedField (Subgroup.zpowers σ) := by
      rw [adjoin_le_iff]
      rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe, mem_fixedField_iff]
      intro τ hτ
      have hg : σ ∈ MulAction.stabilizer (LP ≃ₐ[F] LP) (rootLP f e i) := by
        show σ (rootLP f e i) = rootLP f e i
        rw [autIdx_spec, ← autPerm_apply, h i hi]
      exact (Subgroup.zpowers_le.2 hg) hτ
    exact (mem_fixedField_iff _ _).1 (hle hx) σ (Subgroup.mem_zpowers σ)

theorem exists_aut_of_alt (hA : alternatingGroup (Fin n) ≤ galPermGroup f E e)
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ alternatingGroup (Fin n)) :
    ∃ φ : LP ≃ₐ[F] LP, autPerm f e φ = π := by
  obtain ⟨φ, hφ⟩ := exists_aut_of_mem f e π (hA hπ)
  exact ⟨φ, Equiv.ext fun i => hφ i⟩

/-- **Even elements fixing `S` fix every square root of an element of `K_S`.** -/
theorem fixes_of_even (hA : alternatingGroup (Fin n) ≤ galPermGroup f E e) {y : LP}
    (hy0 : y ≠ 0)
    (hpm : ∀ σ ∈ (fieldS' f e S).fixingSubgroup, σ y = y ∨ σ y = -y)
    (σ : LP ≃ₐ[F] LP) (hσ : σ ∈ (fieldS' f e S).fixingSubgroup)
    (heven : Equiv.Perm.sign (autPerm f e σ) = 1) : σ y = y := by
  classical
  let p : Fin n → Prop := fun i => i ∉ S
  have hofS : ∀ π' : Equiv.Perm {i // p i}, ∀ i ∈ S, Equiv.Perm.ofSubtype π' i = i := fun π' i hi =>
    Equiv.Perm.ofSubtype_apply_of_not_mem π' (by simpa [p] using hi)
  have key : ∀ π' ∈ alternatingGroup {i // p i}, ∀ φ : LP ≃ₐ[F] LP,
      autPerm f e φ = Equiv.Perm.ofSubtype π' → φ y = y := by
    intro π' hπ'
    rw [← Equiv.Perm.closure_three_cycles_eq_alternating] at hπ'
    induction hπ' using Subgroup.closure_induction with
    | mem c hc =>
      intro φ hφ
      have hφS : φ ∈ (fieldS' f e S).fixingSubgroup := by
        rw [mem_fixingSubgroup_fieldS', hφ]; exact hofS c
      have hc3 : c ^ 3 = 1 := by
        rw [← hc.orderOf]; exact pow_orderOf_eq_one c
      have hφ3 : φ ^ 3 = 1 := by
        apply autPerm_injective f e
        rw [map_pow, hφ, ← map_pow, hc3, map_one, map_one]
      rcases hpm φ hφS with h | h
      · exact h
      · exfalso
        have h3 : (φ ^ 3) y = -y := by
          simp only [pow_succ, pow_zero, one_mul, AlgEquiv.mul_apply, h, map_neg, neg_neg]
        rw [hφ3, AlgEquiv.one_apply] at h3
        have : (2 : LP) * y = 0 := by linear_combination h3
        rcases mul_eq_zero.1 this with h2 | h2
        · exact two_ne_zero h2
        · exact hy0 h2
    | one =>
      intro φ hφ
      rw [map_one] at hφ
      rw [autPerm_injective f e (hφ.trans (map_one _).symm)]
      rfl
    | mul a b ha hb iha ihb =>
      intro φ hφ
      have hae : Equiv.Perm.ofSubtype a ∈ alternatingGroup (Fin n) := by
        rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_ofSubtype,
          ← Equiv.Perm.mem_alternatingGroup, ← Equiv.Perm.closure_three_cycles_eq_alternating]
        exact ha
      obtain ⟨φ₁, hφ₁⟩ := exists_aut_of_alt f e hA hae
      have h2 : autPerm f e (φ₁⁻¹ * φ) = Equiv.Perm.ofSubtype b := by
        rw [map_mul, map_inv, hφ₁, hφ, map_mul, inv_mul_cancel_left]
      have e1 := iha φ₁ hφ₁
      have e2 := ihb (φ₁⁻¹ * φ) h2
      have : φ = φ₁ * (φ₁⁻¹ * φ) := by group
      rw [this, AlgEquiv.mul_apply, e2, e1]
    | inv a ha iha =>
      intro φ hφ
      have h2 : autPerm f e φ⁻¹ = Equiv.Perm.ofSubtype a := by
        rw [map_inv, hφ, map_inv, inv_inv]
      have := iha φ⁻¹ h2
      calc φ y = φ (φ⁻¹ y) := by rw [this]
        _ = y := AlgEquiv.apply_symm_apply φ y
  have hfixS : ∀ i ∈ S, autPerm f e σ i = i := (mem_fixingSubgroup_fieldS' f e S σ).1 hσ
  have h1 : ∀ x, p x ↔ p (autPerm f e σ x) := by
    intro x
    simp only [p]
    constructor
    · intro hx hσx
      apply hx
      have := hfixS _ hσx
      rw [← (autPerm f e σ).injective this]
      exact hσx
    · intro hx hxS
      exact hx (by rw [hfixS x hxS]; exact hxS)
  have h2 : ∀ x, autPerm f e σ x ≠ x → p x := fun x hx hxS => hx (hfixS x hxS)
  have h1' : ∀ x, p (autPerm f e σ x) ↔ p x := fun x => (h1 x).symm
  set π' := (autPerm f e σ).subtypePerm h1'
  have hπ : Equiv.Perm.ofSubtype π' = autPerm f e σ := Equiv.Perm.ofSubtype_subtypePerm h1' h2
  apply key π' _ σ hπ.symm
  rw [Equiv.Perm.mem_alternatingGroup, ← Equiv.Perm.sign_ofSubtype, hπ, heven]

/-- **`Θ_{K_S} = K_S^{×2} ∪ w² K_S^{×2}`.** For `x ∈ K_S`: `x` is a square in `L_P` iff `x` or
`w² x` is a square in `K_S`. -/
theorem sq_LP_iff (hA : alternatingGroup (Fin n) ≤ galPermGroup f E e) {x : LP}
    (hx : x ∈ fieldS' f e S) :
    (∃ y : LP, y ^ 2 = x) ↔
      (∃ y ∈ fieldS' f e S, y ^ 2 = x) ∨ (∃ y ∈ fieldS' f e S, y ^ 2 = vdm f e ^ 2 * x) := by
  constructor
  · rintro ⟨y, hy⟩
    by_cases hy0 : y = 0
    · left; exact ⟨0, zero_mem _, by rw [← hy, hy0]⟩
    have hpm : ∀ σ ∈ (fieldS' f e S).fixingSubgroup, σ y = y ∨ σ y = -y := by
      intro σ hσ
      have hσx : σ x = x := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ x hx
      apply sq_eq_sq_iff_eq_or_eq_neg.1
      rw [← map_pow, hy, hσx]
    have hfix : ∀ σ ∈ (fieldS' f e S).fixingSubgroup, σ (y * vdm f e) = y * vdm f e ∨
        (∀ τ ∈ (fieldS' f e S).fixingSubgroup, τ y = y) := by
      intro σ hσ
      by_cases hall : ∀ τ ∈ (fieldS' f e S).fixingSubgroup, τ y = y
      · right; exact hall
      left
      push_neg at hall
      obtain ⟨τ, hτ, hτy⟩ := hall
      have hτy' : τ y = -y := (hpm τ hτ).resolve_left hτy
      have hτodd : Equiv.Perm.sign (autPerm f e τ) = -1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign (autPerm f e τ)) with h | h
        · exact absurd (fixes_of_even f e S hA hy0 hpm τ hτ h) hτy
        · exact h
      rw [map_mul, aut_vdm]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (autPerm f e σ)) with h | h
      · rw [fixes_of_even f e S hA hy0 hpm σ hσ h, h]; simp
      · have hστ : σ * τ⁻¹ ∈ (fieldS' f e S).fixingSubgroup :=
          Subgroup.mul_mem _ hσ (Subgroup.inv_mem _ hτ)
        have hsg : Equiv.Perm.sign (autPerm f e (σ * τ⁻¹)) = 1 := by
          rw [map_mul, map_inv, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, h, hτodd]; rfl
        have e1 := fixes_of_even f e S hA hy0 hpm _ hστ hsg
        have hσy : σ y = -y := by
          have : σ y = (σ * τ⁻¹) (τ y) := by
            rw [AlgEquiv.mul_apply, show τ⁻¹ (τ y) = y from τ.symm_apply_apply y]
          rw [this, hτy', map_neg, e1]
        rw [hσy, h]; simp
    by_cases hall : ∀ τ ∈ (fieldS' f e S).fixingSubgroup, τ y = y
    · left
      refine ⟨y, ?_, hy⟩
      rw [← IsGalois.fixedField_fixingSubgroup (fieldS' f e S)]
      exact (mem_fixedField_iff _ _).2 hall
    · right
      refine ⟨y * vdm f e, ?_, by rw [mul_pow, hy, mul_comm]⟩
      rw [← IsGalois.fixedField_fixingSubgroup (fieldS' f e S)]
      refine (mem_fixedField_iff _ _).2 fun σ hσ => ?_
      exact (hfix σ hσ).resolve_right hall
  · rintro (⟨y, -, hy⟩ | ⟨y, -, hy⟩)
    · exact ⟨y, hy⟩
    · refine ⟨y / vdm f e, ?_⟩
      have hv := vdm_ne_zero f e
      rw [div_pow, hy]
      field_simp


end Generic

end GaloisGroups.E2E.TowersField
