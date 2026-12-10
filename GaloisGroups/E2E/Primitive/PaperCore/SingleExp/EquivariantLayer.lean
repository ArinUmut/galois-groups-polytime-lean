import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

/-!
# The equivariant layer: indexed fibres, wreath products and signed torsors

`GaloisGroups.E2E.Primitive.PaperCore.SingleExp.EquivariantLayer`

This module formalizes the equivariance layer of the single-exponential stage
(`V5 C-01`, `Def B.17`, `Prop B.18`, `Lem B.16`, `V5 m-05`):

* `wreathPerm σ τ` is the permutation `(i, c) ↦ (σ i, τ i c)` of the indexed fibre set
  `ι × C`; `wreathPerm_mul` records the composition law
  `(σ₁, τ₁)(σ₂, τ₂) = (σ₁σ₂, i ↦ τ₁(σ₂ i) τ₂ i)`.
* `wreathSet H P` is the wreath product `H ≀ P` as a subgroup of `Equiv.Perm (ι × C)`, and
  `mem_wreathSet_iff` is the "literal on indexed fibres" membership: a permutation lies in
  `H ≀ P` iff it has the form `(σ, τ)` with `σ ∈ P` and every fibre permutation `τ i` in `H`.
  `wreathSet_decomp` extracts this decomposition for a subgroup `G ≤ H ≀ P`.
* `Theta η = ∑ j, η j • X j` is the alignment polynomial of a coefficient family
  `η : C → M`.  `rename_Theta` is the alignment equivariance: if `η₁ j = η_c (σ j)` then
  renaming by `σ` turns `Theta η₁` into `Theta η_c`; `rename_Theta'` is the same statement
  with the composition convention `η₁ ∘ σ = η_c` and the inverse permutation.
* `SignTorsor C = ℤˣ × C` is the signed torsor of `Lem B.16`: the first component is the
  sign group `ℤˣ = {±1}` (whose additive notation is `ZMod 2`), so the C-component and the
  sign are kept apart instead of being identified by their value.  `SignTorsor.mk_eq_mk_iff`
  is componentwise equality, `SignTorsor.proj` is the projection to `C` (a homomorphism),
  the action of `ℤˣ` on the sign component is free (`SignTorsor.smul_eq_self_iff`), it is
  simply transitive on each fibre (`SignTorsor.exists_unique_smul_of_snd_eq`), and
  `SignTorsor.signTorsorEquiv` identifies the torsor with `ℤˣ × C`.

## Main results

* `wreathPerm_mul`, `wreathSet`, `mem_wreathSet_iff`, `wreathSet_decomp`, `wreathSMul`.
* `Theta`, `Theta_eq_sum`, `rename_Theta`, `rename_Theta'`.
* `SignTorsor.mk_eq_mk_iff`, `SignTorsor.proj`, `SignTorsor.smul_eq_self_iff`,
  `SignTorsor.exists_unique_smul_of_snd_eq`, `SignTorsor.signTorsorEquiv`.

## References

* `research/paper_m8/`, `Def B.17`, `Prop B.18`, `Lem B.16`; review items `V5 C-01`,
  `V5 m-05`.
-/

namespace GaloisGroups.E2E.Primitive.PaperCore.SingleExp

noncomputable section

set_option linter.unusedSectionVars false

/-! ## 1. Wreath products on indexed fibres (`Def B.17`, `Prop B.18`) -/

section Wreath

variable {ι C : Type*}

/-- The permutation `(i, c) ↦ (σ i, τ i c)` of the indexed fibre set `ι × C`. -/
def wreathPerm (σ : Equiv.Perm ι) (τ : ι → Equiv.Perm C) : Equiv.Perm (ι × C) where
  toFun p := (σ p.1, τ p.1 p.2)
  invFun p := (σ.symm p.1, (τ (σ.symm p.1)).symm p.2)
  left_inv p := by
    obtain ⟨i, c⟩ := p
    simp
  right_inv p := by
    obtain ⟨i, c⟩ := p
    simp

@[simp]
theorem wreathPerm_apply (σ : Equiv.Perm ι) (τ : ι → Equiv.Perm C) (i : ι) (c : C) :
    wreathPerm σ τ (i, c) = (σ i, τ i c) := rfl

/-- The identity of the wreath product. -/
theorem wreathPerm_one :
    (wreathPerm (1 : Equiv.Perm ι) (fun _ => 1) : Equiv.Perm (ι × C)) = 1 := by
  apply Equiv.ext
  intro p
  obtain ⟨i, c⟩ := p
  rfl

/-- The composition law `(σ₁, τ₁)(σ₂, τ₂) = (σ₁σ₂, i ↦ τ₁(σ₂ i) τ₂ i)` of the wreath product. -/
theorem wreathPerm_mul (σ₁ σ₂ : Equiv.Perm ι) (τ₁ τ₂ : ι → Equiv.Perm C) :
    wreathPerm σ₁ τ₁ * wreathPerm σ₂ τ₂
      = wreathPerm (σ₁ * σ₂) (fun i => τ₁ (σ₂ i) * τ₂ i) := by
  apply Equiv.ext
  intro p
  obtain ⟨i, c⟩ := p
  rfl

variable {H : Subgroup (Equiv.Perm C)} {P : Subgroup (Equiv.Perm ι)}

/-- The wreath product `H ≀ P` as a subgroup of `Equiv.Perm (ι × C)`: the permutations
`(i, c) ↦ (σ i, τ i c)` with `σ ∈ P` and `τ i ∈ H` for every `i`. -/
def wreathSet (H : Subgroup (Equiv.Perm C)) (P : Subgroup (Equiv.Perm ι)) :
    Subgroup (Equiv.Perm (ι × C)) where
  carrier := {e | ∃ σ ∈ P, ∃ τ : ι → Equiv.Perm C,
    (∀ i, τ i ∈ H) ∧ e = (wreathPerm σ τ : Equiv.Perm (ι × C))}
  one_mem' := ⟨1, P.one_mem, fun _ => 1, fun _ => H.one_mem, wreathPerm_one⟩
  mul_mem' := by
    intro e₁ e₂ h₁ h₂
    obtain ⟨σ₁, hσ₁, τ₁, hτ₁, he₁⟩ := h₁
    obtain ⟨σ₂, hσ₂, τ₂, hτ₂, he₂⟩ := h₂
    refine ⟨σ₁ * σ₂, P.mul_mem hσ₁ hσ₂, fun i => τ₁ (σ₂ i) * τ₂ i,
      fun i => H.mul_mem (hτ₁ _) (hτ₂ _), ?_⟩
    rw [he₁, he₂, wreathPerm_mul]
  inv_mem' := by
    intro e he
    obtain ⟨σ, hσ, τ, hτ, he⟩ := he
    refine ⟨σ⁻¹, P.inv_mem hσ, fun i => (τ (σ⁻¹ i))⁻¹, fun i => H.inv_mem (hτ _), ?_⟩
    rw [he]
    apply Equiv.ext
    intro p
    obtain ⟨i, c⟩ := p
    simp [wreathPerm, Equiv.Perm.inv_def]

/-- **Literal membership on indexed fibres**: `e ∈ H ≀ P` iff `e (i, c) = (σ i, τ i c)` with
`σ ∈ P` and `τ i ∈ H`. -/
theorem mem_wreathSet_iff {e : Equiv.Perm (ι × C)} :
    e ∈ wreathSet H P ↔ ∃ σ ∈ P, ∃ τ : ι → Equiv.Perm C,
      (∀ i, τ i ∈ H) ∧ ∀ i c, e (i, c) = (σ i, τ i c) := by
  constructor
  · rintro ⟨σ, hσ, τ, hτ, rfl⟩
    exact ⟨σ, hσ, τ, hτ, fun i c => rfl⟩
  · rintro ⟨σ, hσ, τ, hτ, he⟩
    refine ⟨σ, hσ, τ, hτ, ?_⟩
    apply Equiv.ext
    intro p
    obtain ⟨i, c⟩ := p
    exact he i c

/-- If `G ≤ H ≀ P`, every element of `G` decomposes literally on the indexed fibres. -/
theorem wreathSet_decomp {G : Subgroup (Equiv.Perm (ι × C))} (hG : G ≤ wreathSet H P)
    (g : G) : ∃ σ ∈ P, ∃ τ : ι → Equiv.Perm C, (∀ i, τ i ∈ H) ∧
      ∀ i c, (g : Equiv.Perm (ι × C)) (i, c) = (σ i, τ i c) :=
  mem_wreathSet_iff.mp (hG g.2)

/-- The action of the wreath product `H ≀ P` on the indexed fibres. -/
instance wreathSMul : MulAction (wreathSet H P) (ι × C) where
  smul x p := (x : Equiv.Perm (ι × C)) p
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The action is the permutation action through the embedding `H ≀ P ≤ Perm (ι × C)`. -/
theorem wreathSMul_def (x : wreathSet H P) (p : ι × C) :
    x • p = (x : Equiv.Perm (ι × C)) p := rfl

/-- A fibre permutation fixes the block of the fibre: the first coordinate of `x • (i, c)`
does not depend on `c`. -/
theorem wreathSMul_fst (x : wreathSet H P) (i : ι) (c c' : C) :
    (x • (i, c)).1 = (x • (i, c')).1 := by
  obtain ⟨σ, -, τ, -, h⟩ := mem_wreathSet_iff.mp x.2
  show ((x : Equiv.Perm (ι × C)) (i, c)).1 = ((x : Equiv.Perm (ι × C)) (i, c')).1
  rw [h i c, h i c']

end Wreath

/-! ## 2. Alignment equivariance (`Prop B.18`) -/

section Alignment

variable {C M : Type*} [CommSemiring M] [Fintype C]

/-- The alignment polynomial `Θ η = ∑ j, η j • X j` of a coefficient family `η : C → M`. -/
def Theta (η : C → M) : MvPolynomial C M :=
  ∑ j : C, η j • MvPolynomial.X j

/-- `Θ η` written with explicit coefficients, `∑ j, C (η j) * X j`. -/
theorem Theta_eq_sum (η : C → M) :
    Theta η = ∑ j : C, MvPolynomial.C (η j) * MvPolynomial.X j := by
  rw [Theta]
  exact Finset.sum_congr rfl fun j _ => MvPolynomial.smul_eq_C_mul _ _

/-- **Alignment equivariance**: if the coefficient families agree along `σ`,
`η₁ j = η_c (σ j)`, then renaming `Θ η₁` by `σ` gives `Θ η_c`. -/
theorem rename_Theta (σ : Equiv.Perm C) {η₁ ηc : C → M}
    (h : ∀ j, η₁ j = ηc (σ j)) :
    MvPolynomial.rename σ (Theta η₁) = Theta ηc := by
  rw [Theta_eq_sum, Theta_eq_sum, map_sum]
  calc ∑ j : C, MvPolynomial.rename σ (MvPolynomial.C (η₁ j) * MvPolynomial.X j)
      = ∑ j : C, MvPolynomial.C (η₁ j) * MvPolynomial.X (σ j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]
    _ = ∑ j : C, MvPolynomial.C (ηc (σ j)) * MvPolynomial.X (σ j) := by
        exact Finset.sum_congr rfl fun j _ => by rw [h j]
    _ = ∑ k : C, MvPolynomial.C (ηc k) * MvPolynomial.X k :=
        Equiv.sum_comp σ (fun k => MvPolynomial.C (ηc k) * MvPolynomial.X k)

/-- Alignment equivariance with the composition convention `η₁ ∘ σ = η_c`: renaming by
`σ⁻¹` turns `Θ η₁` into `Θ η_c`. -/
theorem rename_Theta' (σ : Equiv.Perm C) {η₁ ηc : C → M}
    (h : ∀ j, η₁ (σ j) = ηc j) :
    MvPolynomial.rename (σ⁻¹ : Equiv.Perm C) (Theta η₁) = Theta ηc := by
  rw [Equiv.Perm.inv_def]
  refine rename_Theta (σ.symm) (η₁ := η₁) (ηc := ηc) ?_
  intro j
  have hj : η₁ j = η₁ (σ (σ.symm j)) := by rw [σ.apply_symm_apply]
  rw [hj, h (σ.symm j)]

end Alignment

/-! ## 3. Signed torsors (`Lem B.16`, `V5 m-05`) -/

section SignedTorsor

/-- The signed torsor over `C`: a sign `s ∈ ℤˣ = {±1}` together with a label `c : C`.  The
sign group is the two-element group whose additive notation is `ZMod 2`; keeping it as a
separate factor tags the sign so that `(s, c)` and `(s', c)` are equal only when `s = s'`. -/
abbrev SignTorsor (C : Type*) := ℤˣ × C

namespace SignTorsor

variable {C : Type*} [Group C]

/-- Equality in the signed torsor is componentwise. -/
theorem mk_eq_mk_iff (s s' : ℤˣ) (c c' : C) :
    ((s, c) : SignTorsor C) = (s', c') ↔ s = s' ∧ c = c' :=
  Prod.ext_iff

/-- Distinct signs over the same label give distinct torsor elements: the sign is part of
the value, so there is no value collision. -/
theorem mk_ne_mk_of_left_ne {s s' : ℤˣ} (h : s ≠ s') (c c' : C) :
    ((s, c) : SignTorsor C) ≠ (s', c') := by
  rintro hh
  exact h (mk_eq_mk_iff s s' c c' |>.mp hh).1

/-- The projection of the signed torsor to its label. -/
def proj : SignTorsor C →* C :=
  MonoidHom.snd ℤˣ C

@[simp]
theorem proj_apply (x : SignTorsor C) : proj x = x.2 := rfl

theorem proj_mul (x y : SignTorsor C) : proj (x * y) = proj x * proj y :=
  map_mul proj x y

/-- The action of the sign group on the sign component of the torsor. -/
instance instMulAction : MulAction ℤˣ (SignTorsor C) where
  smul a x := (a * x.1, x.2)
  one_smul x := by
    show ((1 : ℤˣ) * x.1, x.2) = x
    rw [one_mul]
  mul_smul a b x := by
    show ((a * b) * x.1, x.2) = (a * (b * x.1), x.2)
    rw [mul_assoc]

@[simp]
theorem smul_def (a : ℤˣ) (x : SignTorsor C) : a • x = (a * x.1, x.2) := rfl

/-- The action on the sign component is free. -/
theorem smul_eq_self_iff (a : ℤˣ) (x : SignTorsor C) : a • x = x ↔ a = 1 := by
  rw [smul_def, mk_eq_mk_iff]
  constructor
  · rintro ⟨h, -⟩
    have h1 : a * x.1 = 1 * x.1 := by simpa using h
    exact mul_right_cancel h1
  · rintro rfl
    simp

/-- On a fibre (two torsor elements with the same label) the sign action is simply
transitive: there is exactly one sign carrying `x` to `y`. -/
theorem exists_unique_smul_of_snd_eq (x y : SignTorsor C) (h : x.2 = y.2) :
    ∃! a : ℤˣ, a • x = y := by
  refine ⟨y.1 * x.1⁻¹, ?_, ?_⟩
  · show (y.1 * x.1⁻¹) • x = y
    rw [smul_def, mk_eq_mk_iff]
    exact ⟨by group, h⟩
  · intro a ha
    have ha' : a • x = y := ha
    rw [smul_def, mk_eq_mk_iff] at ha'
    calc a = a * x.1 * x.1⁻¹ := by group
      _ = y.1 * x.1⁻¹ := by rw [ha'.1]

/-- The signed torsor is the product of the sign group and the label group. -/
def signTorsorEquiv : SignTorsor C ≃* (ℤˣ × C) :=
  MulEquiv.refl _

end SignTorsor

end SignedTorsor

end

end GaloisGroups.E2E.Primitive.PaperCore.SingleExp
