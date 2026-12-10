import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

/-!
# Orthogonal signs: the sign of an involution and the subgroups `Ω ≤ O`

`GaloisGroups.E2E.Primitive.PaperCore.AffineKernels.OrthogonalSigns`

This module formalizes the sign separation used in `V5 M-06` (`Lem F.19`).

For an involution `r` of a finite set the permutation sign is `(-1)` to the number of
transposition pairs, i.e. `(-1)^((|X| - |X^r|)/2)` where `X^r` is the fixed-point set
(`sign_involution`). The proof pairs every non-fixed point with its image, removes one
transposition `{x, r x}` at a time and uses that the fixed-point set grows by two.

For a quadratic form `Q` on a finite vector space `V` the orthogonal group `O` is the
group of linear equivalences preserving `Q` pointwise. It acts on the level sets
`X_d = {v | Q v = d}`, the determinant and the permutation sign give homomorphisms
`O → Fˣ` and `O → ℤˣ`, and `Ω` is the intersection of their kernels with `O`.

## Main results

* `sign_involution`: for an involution `r`, `sign r = (-1)^((|X| - |X^r|)/2)`.
* `QuadraticFormData`: a quadratic form with its polar form, `Q (v + w) = Q v + Q w + B v w`
  and `Q (c • v) = c^2 Q v`.
* `QuadraticFormData.Q_neg`, `QuadraticFormData.polar_self`, `QuadraticFormData.polar_preserved`:
  `Q (-v) = Q v`, `B v v = 2 Q v`, and a `Q`-preserving linear map preserves the polar form.
* `orthogonalGroup`, `detHom`, `spinorSign`, `Omega`: the group `O` and the subgroups
  `Ω = O ⊓ ker det ⊓ ker sn` with `Omega_le_orthogonal`, `Omega_le_ker_det`,
  `Omega_le_ker_spinorSign` and `mem_Omega_iff`.
* `orthogonalGroup_preserves_levelSet`: every `g ∈ O` preserves every level set `X_d`.
* The explicit quadratic space `F₃⁴` with `Q x = x₀^2 + x₁ x₂ + x₃^2`: the negation
  `Q3_neg_preserved` has determinant one (`det_neg_id`) and sign one
  (`sign_neg`), and the coordinate swap `swap12` has sign `-1` (`sign_swap12`).

## References

* `research/paper_m8/ADVERSARIAL_REVIEW_V5_EXTERNAL.md`, item `M-06` (`Lem F.19`).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace GaloisGroups.E2E.Primitive.PaperCore.AffineKernels

/-! ## 1. The permutation sign of an involution -/

section SignInvolution

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The fixed points of a permutation, as a finset. -/
def fixedFinset (r : Equiv.Perm α) : Finset α :=
  Finset.univ.filter fun x => r x = x

theorem card_fixedPoints_eq_filter (r : Equiv.Perm α) :
    Fintype.card (Function.fixedPoints r) = (fixedFinset r).card :=
  Fintype.card_subtype fun x => r x = x

theorem r_apply_apply {r : Equiv.Perm α} (hr : r * r = 1) (x : α) : r (r x) = x := by
  have h := Equiv.congr_fun hr x
  simpa using h

/-- For an involution `r` and `y ∉ {x, r x}` the transposition `{x, r x}` fixes `r y`. -/
theorem swap_apply_r_of_ne {r : Equiv.Perm α} (hr : r * r = 1) {x y : α} (hyx : y ≠ x)
    (hyrx : y ≠ r x) : Equiv.swap x (r x) (r y) = r y := by
  refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
  · intro h
    exact hyrx (by rw [← h, r_apply_apply hr])
  · intro h
    exact hyx (Equiv.injective r h)

theorem swap_mul_comm {r : Equiv.Perm α} (hr : r * r = 1) {x : α} (hx : r x ≠ x) :
    Equiv.swap x (r x) * r = r * Equiv.swap x (r x) := by
  ext y
  show Equiv.swap x (r x) (r y) = r (Equiv.swap x (r x) y)
  rcases eq_or_ne y x with rfl | hyx
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_right, r_apply_apply hr]
  · rcases eq_or_ne y (r x) with rfl | hyrx
    · rw [r_apply_apply hr, Equiv.swap_apply_right, Equiv.swap_apply_left]
    · rw [swap_apply_r_of_ne hr hyx hyrx, Equiv.swap_apply_of_ne_of_ne hyx hyrx]

theorem isInvolution_swap_mul {r : Equiv.Perm α} (hr : r * r = 1) {x : α} (hx : r x ≠ x) :
    (Equiv.swap x (r x) * r) * (Equiv.swap x (r x) * r) = 1 := by
  ext y
  show Equiv.swap x (r x) (r (Equiv.swap x (r x) (r y))) = y
  by_cases hyx : y = x
  · rw [hyx, Equiv.swap_apply_right, Equiv.swap_apply_right]
  · by_cases hyrx : y = r x
    · rw [hyrx, r_apply_apply hr, Equiv.swap_apply_left, r_apply_apply hr,
        Equiv.swap_apply_left]
    · rw [swap_apply_r_of_ne hr hyx hyrx, r_apply_apply hr,
        Equiv.swap_apply_of_ne_of_ne hyx hyrx]

theorem fixedFinset_swap_mul {r : Equiv.Perm α} (hr : r * r = 1) {x : α} (hx : r x ≠ x) :
    fixedFinset (Equiv.swap x (r x) * r) =
      insert x (insert (r x) (fixedFinset r)) := by
  ext y
  simp only [fixedFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  show Equiv.swap x (r x) (r y) = y ↔ y = x ∨ y = r x ∨ r y = y
  by_cases hyx : y = x
  · subst hyx
    rw [Equiv.swap_apply_right]
    simp
  · by_cases hyrx : y = r x
    · subst hyrx
      rw [r_apply_apply hr, Equiv.swap_apply_left]
      simp
    · rw [swap_apply_r_of_ne hr hyx hyrx]
      constructor
      · intro h
        exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact absurd h hyx
        · exact absurd h hyrx
        · exact h

theorem card_fixedPoints_swap_mul {r : Equiv.Perm α} (hr : r * r = 1) {x : α}
    (hx : r x ≠ x) :
    Fintype.card (Function.fixedPoints (Equiv.swap x (r x) * r)) =
      Fintype.card (Function.fixedPoints r) + 2 := by
  rw [card_fixedPoints_eq_filter, card_fixedPoints_eq_filter, fixedFinset_swap_mul hr hx]
  have hx' : x ∉ fixedFinset r := by
    simp only [fixedFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hx
  have hrx : r x ∉ fixedFinset r := by
    simp only [fixedFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    exact hx ((r_apply_apply hr x).symm.trans h).symm
  have h2 : (insert x (insert (r x) (fixedFinset r))).card =
      (insert (r x) (fixedFinset r)).card + 1 :=
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hx ∘ Eq.symm, hx'⟩)
  have h1 : (insert (r x) (fixedFinset r)).card = (fixedFinset r).card + 1 :=
    Finset.card_insert_of_notMem hrx
  omega

/-- The sign of an involution, in the form used by the reduction: if the number of
non-fixed points is `m`, then the sign is `(-1)^(m/2)` and `m` is even. -/
theorem sign_involution_aux :
    ∀ (m : ℕ) {α : Type*} [Fintype α] [DecidableEq α] (r : Equiv.Perm α), r * r = 1 →
      Fintype.card α - Fintype.card (Function.fixedPoints r) = m →
      Equiv.Perm.sign r = (-1 : ℤˣ) ^ (m / 2) ∧ 2 ∣ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro α _ _ r hr hm
    by_cases h : ∀ y, r y = y
    · have hr1 : r = 1 := Equiv.ext h
      have hsign : Equiv.Perm.sign r = 1 := by
        rw [hr1]
        exact Equiv.Perm.sign_one
      have hcard : Fintype.card (Function.fixedPoints r) = Fintype.card α := by
        rw [card_fixedPoints_eq_filter]
        have hfs : fixedFinset r = Finset.univ := by
          apply Finset.filter_true_of_mem
          intro y _
          exact h y
        rw [hfs, Finset.card_univ]
      have hm0 : m = 0 := by omega
      rw [hm0]
      exact ⟨by simpa using hsign, by norm_num⟩
    · obtain ⟨x, hx⟩ := not_forall.mp h
      have hfix2 := card_fixedPoints_swap_mul hr hx
      have hinv := isInvolution_swap_mul hr hx
      have hle : Fintype.card (Function.fixedPoints (Equiv.swap x (r x) * r)) ≤
          Fintype.card α := Fintype.card_subtype_le _
      have hm2 : 2 ≤ m := by omega
      have hm' : Fintype.card α -
          Fintype.card (Function.fixedPoints (Equiv.swap x (r x) * r)) = m - 2 := by
        omega
      obtain ⟨hs, hd⟩ := ih (m - 2) (by omega) (Equiv.swap x (r x) * r) hinv hm'
      have hss : Equiv.Perm.sign (Equiv.swap x (r x) * r) =
          (-1 : ℤˣ) * Equiv.Perm.sign r := by
        rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (Ne.symm hx)]
      rw [hss] at hs
      constructor
      · have h2 : (m - 2) / 2 + 1 = m / 2 := by
          rw [← Nat.add_mul_div_right (m - 2) 1 (by norm_num : 0 < 2)]
          congr 1
          omega
        have hmul : (-1 : ℤˣ) * (-1) = 1 := by norm_num
        calc Equiv.Perm.sign r = 1 * Equiv.Perm.sign r := (one_mul _).symm
          _ = ((-1 : ℤˣ) * (-1)) * Equiv.Perm.sign r := by rw [hmul]
          _ = (-1 : ℤˣ) * ((-1) * Equiv.Perm.sign r) := by rw [mul_assoc]
          _ = (-1 : ℤˣ) * (-1) ^ ((m - 2) / 2) := by rw [← hs]
          _ = (-1 : ℤˣ) ^ ((m - 2) / 2 + 1) := by rw [pow_succ']
          _ = (-1 : ℤˣ) ^ (m / 2) := by rw [h2]
      · omega

/-- **The sign of an involution**: for `r * r = 1` the permutation sign is `(-1)` to half the
number of moved points, `sign r = (-1)^((|X| - |X^r|)/2)`. -/
theorem sign_involution {α : Type*} [Fintype α] [DecidableEq α] (r : Equiv.Perm α)
    (hr : r * r = 1) :
    Equiv.Perm.sign r =
      (-1 : ℤˣ) ^ ((Fintype.card α - Fintype.card (Function.fixedPoints r)) / 2) :=
  (sign_involution_aux _ r hr rfl).1

end SignInvolution

/-! ## 2. Sign separation and the subgroup `Ω` -/

section Quadratic

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]

/-- A quadratic form on `V` together with its polar form `B v w = Q (v + w) - Q v - Q w`. -/
structure QuadraticFormData (F V : Type*) [Field F] [AddCommGroup V] [Module F V] where
  /-- The quadratic form. -/
  Q : V → F
  /-- The polar form. -/
  polar : V → V → F
  /-- The form vanishes at the origin. -/
  Q_zero : Q 0 = 0
  /-- The parallelogram identity defining the polar form. -/
  Q_add : ∀ v w : V, Q (v + w) = Q v + Q w + polar v w
  /-- Homogeneity of a quadratic form. -/
  Q_smul : ∀ (c : F) (v : V), Q (c • v) = c ^ 2 * Q v

namespace QuadraticFormData

variable (q : QuadraticFormData F V)

/-- `Q (-v) = Q v`. -/
theorem Q_neg (v : V) : q.Q (-v) = q.Q v := by
  have h := q.Q_smul (-1) v
  rw [neg_one_smul] at h
  simpa using h

/-- `Q (v + v) = 2 Q v + B v v`. -/
theorem Q_add_self (v : V) : q.Q (v + v) = 2 * q.Q v + q.polar v v := by
  rw [q.Q_add, two_mul]

/-- The polar form is the polarization of the quadratic form: `B v v = 2 Q v`. -/
theorem polar_self (v : V) : q.polar v v = 2 * q.Q v := by
  have h1 : q.Q (v + v) = q.Q v + q.Q v + q.polar v v := q.Q_add v v
  have h2 : q.Q (v + v) = (2 : F) ^ 2 * q.Q v := by
    rw [← two_smul F v]
    exact q.Q_smul 2 v
  rw [h2] at h1
  calc q.polar v v = (q.Q v + q.Q v + q.polar v v) - (q.Q v + q.Q v) := by ring
    _ = (2 : F) ^ 2 * q.Q v - (q.Q v + q.Q v) := by rw [← h1]
    _ = 2 * q.Q v := by ring

/-- A linear map preserving `Q` preserves the polar form. -/
theorem polar_preserved {φ : V →ₗ[F] V} (hQ : ∀ v, q.Q (φ v) = q.Q v) (v w : V) :
    q.polar (φ v) (φ w) = q.polar v w := by
  have h1 : q.Q (φ v + φ w) = q.Q (φ v) + q.Q (φ w) + q.polar (φ v) (φ w) := q.Q_add _ _
  have h2 : q.Q (v + w) = q.Q v + q.Q w + q.polar v w := q.Q_add v w
  simp only [← map_add, hQ] at h1
  have h3 : q.Q v + q.Q w + q.polar (φ v) (φ w) = q.Q v + q.Q w + q.polar v w :=
    h1.symm.trans h2
  calc q.polar (φ v) (φ w) =
        (q.Q v + q.Q w + q.polar (φ v) (φ w)) - (q.Q v + q.Q w) := by ring
    _ = (q.Q v + q.Q w + q.polar v w) - (q.Q v + q.Q w) := by rw [h3]
    _ = q.polar v w := by ring

/-- The orthogonal group `O`: the linear equivalences preserving `Q` pointwise. -/
def orthogonalGroup : Subgroup (V ≃ₗ[F] V) where
  carrier := {g | ∀ v, q.Q (g v) = q.Q v}
  one_mem' := by intro v; simp
  mul_mem' := by
    intro g h hg hh v
    rw [LinearEquiv.mul_apply, hg, hh]
  inv_mem' := by
    intro g hg v
    have h := hg (g.symm v)
    rw [g.apply_symm_apply] at h
    exact h.symm

theorem mem_orthogonalGroup {g : V ≃ₗ[F] V} :
    g ∈ q.orthogonalGroup ↔ ∀ v, q.Q (g v) = q.Q v := Iff.rfl

/-- The quadratic level set `X_d = {v | Q v = d}`. -/
def levelSet (d : F) : Set V := {v | q.Q v = d}

theorem orthogonalGroup_maps_levelSet {g : V ≃ₗ[F] V} (hg : g ∈ q.orthogonalGroup)
    (d : F) : Set.MapsTo g (q.levelSet d) (q.levelSet d) := by
  intro v hv
  exact (hg v).trans hv

theorem orthogonalGroup_image_levelSet {g : V ≃ₗ[F] V} (hg : g ∈ q.orthogonalGroup)
    (d : F) : g '' q.levelSet d = q.levelSet d := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact q.orthogonalGroup_maps_levelSet hg d hv
  · intro v hv
    exact ⟨g.symm v, ((q.orthogonalGroup.inv_mem hg) v).trans hv, g.apply_symm_apply v⟩

end QuadraticFormData

/-- The determinant homomorphism `GL(V) → Fˣ`. -/
def detHom : (V ≃ₗ[F] V) →* Fˣ := LinearEquiv.det

/-- The permutation sign of a linear equivalence, as a homomorphism `GL(V) → ℤˣ`. -/
def spinorSign : (V ≃ₗ[F] V) →* ℤˣ where
  toFun g := Equiv.Perm.sign g.toEquiv
  map_one' := Equiv.Perm.sign_one
  map_mul' g h := by
    rw [show (g * h).toEquiv = g.toEquiv * h.toEquiv from rfl, Equiv.Perm.sign_mul]

theorem spinorSign_apply (g : V ≃ₗ[F] V) : spinorSign g = Equiv.Perm.sign g.toEquiv := rfl

namespace QuadraticFormData

variable (q : QuadraticFormData F V)

/-- `Ω = O ⊓ ker det ⊓ ker sn`, the subgroup of `O` with determinant one and spinor sign
one. -/
def Omega : Subgroup (V ≃ₗ[F] V) :=
  q.orthogonalGroup ⊓ (detHom (F := F) (V := V)).ker ⊓ (spinorSign (F := F) (V := V)).ker

theorem Omega_le_orthogonal : q.Omega ≤ q.orthogonalGroup :=
  inf_le_left.trans inf_le_left

theorem Omega_le_ker_det : q.Omega ≤ (detHom (F := F) (V := V)).ker :=
  inf_le_left.trans inf_le_right

theorem Omega_le_ker_spinorSign : q.Omega ≤ (spinorSign (F := F) (V := V)).ker :=
  inf_le_right

theorem mem_Omega_iff {g : V ≃ₗ[F] V} :
    g ∈ q.Omega ↔ g ∈ q.orthogonalGroup ∧ detHom g = 1 ∧ spinorSign g = 1 := by
  rw [Omega, Subgroup.mem_inf, Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mem_ker]
  tauto

/-- For `g ∈ O`: `g ∈ Ω` iff `det g = 1` and `sn g = 1`. -/
theorem mem_Omega_iff_of_mem {g : V ≃ₗ[F] V} (hg : g ∈ q.orthogonalGroup) :
    g ∈ q.Omega ↔ detHom g = 1 ∧ spinorSign g = 1 := by
  rw [q.mem_Omega_iff]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    exact ⟨hg, h⟩

end QuadraticFormData

end Quadratic

/-! ## 3. The explicit quadratic space `F₃⁴` -/

section F3Fourth

/-- The quadratic form `Q x = x₀^2 + x₁ x₂ + x₃^2` on `F₃⁴`. -/
def Q3 (x : Fin 4 → ZMod 3) : ZMod 3 := x 0 ^ 2 + x 1 * x 2 + x 3 ^ 2

/-- The polar form of `Q3`: `B v w = 2 v₀ w₀ + v₁ w₂ + v₂ w₁ + 2 v₃ w₃`. -/
def B3 (v w : Fin 4 → ZMod 3) : ZMod 3 :=
  2 * v 0 * w 0 + v 1 * w 2 + v 2 * w 1 + 2 * v 3 * w 3

theorem Q3_add (v w : Fin 4 → ZMod 3) : Q3 (v + w) = Q3 v + Q3 w + B3 v w := by
  simp only [Q3, B3, Pi.add_apply]
  ring

theorem Q3_smul (c : ZMod 3) (v : Fin 4 → ZMod 3) : Q3 (c • v) = c ^ 2 * Q3 v := by
  simp only [Q3, Pi.smul_apply, smul_eq_mul]
  ring

/-- The `F₃⁴` model `Q x = x₀^2 + x₁ x₂ + x₃^2` as a quadratic form. -/
def q3 : QuadraticFormData (ZMod 3) (Fin 4 → ZMod 3) where
  Q := Q3
  polar := B3
  Q_zero := by simp [Q3]
  Q_add := Q3_add
  Q_smul := Q3_smul

theorem card_fin4_zmod3 : Fintype.card (Fin 4 → ZMod 3) = 81 := by
  rw [Fintype.card_pi]
  simp

/-- Negation preserves `Q3`. -/
theorem Q3_neg (x : Fin 4 → ZMod 3) : Q3 (-x) = Q3 x := by
  simp only [Q3, Pi.neg_apply, neg_sq, neg_mul_neg]

/-- Negation as a permutation of `F₃⁴`. -/
def negPerm : Equiv.Perm (Fin 4 → ZMod 3) where
  toFun x := -x
  invFun x := -x
  left_inv x := by simp
  right_inv x := by simp

@[simp]
theorem negPerm_apply (x : Fin 4 → ZMod 3) : negPerm x = -x := rfl

theorem negPerm_mul_self : negPerm * negPerm = 1 := by
  ext x
  simp [negPerm]

theorem fixedPoints_negPerm : Function.fixedPoints negPerm = {0} := by
  have h : ∀ x : Fin 4 → ZMod 3, -x = x ↔ x = 0 := by decide
  ext x
  simpa [Function.fixedPoints, Function.IsFixedPt] using h x

theorem card_fixedPoints_negPerm : Fintype.card (Function.fixedPoints negPerm) = 1 := by
  rw [card_fixedPoints_eq_filter]
  decide

/-- The permutation sign of the negation on `F₃⁴`: `(-1)^((81-1)/2) = 1`. -/
theorem sign_negPerm : Equiv.Perm.sign negPerm = 1 := by
  rw [sign_involution negPerm negPerm_mul_self, card_fixedPoints_negPerm, card_fin4_zmod3]
  decide

/-- The negation as a linear equivalence of `F₃⁴`. -/
def negLin : (Fin 4 → ZMod 3) ≃ₗ[ZMod 3] (Fin 4 → ZMod 3) :=
  LinearEquiv.ofLinearMap (-LinearMap.id) (-LinearMap.id) (by ext v; simp) (by ext v; simp)

@[simp]
theorem negLin_apply (v : Fin 4 → ZMod 3) : negLin v = -v := rfl

theorem negLin_toEquiv : negLin.toEquiv = negPerm := by
  ext v
  rfl

/-- The determinant of the negation on the four-dimensional space is `(-1)^4 = 1`. -/
theorem det_neg_id :
    LinearMap.det (-LinearMap.id : (Fin 4 → ZMod 3) →ₗ[ZMod 3] (Fin 4 → ZMod 3)) = 1 := by
  have h : (-LinearMap.id : (Fin 4 → ZMod 3) →ₗ[ZMod 3] (Fin 4 → ZMod 3)) =
      (-1 : ZMod 3) • LinearMap.id := by
    ext v
    simp
  rw [h, LinearMap.det_smul]
  have hf : Module.finrank (ZMod 3) (Fin 4 → ZMod 3) = 4 := by
    rw [Module.finrank_fintype_fun_eq_card]
    simp
  rw [hf, LinearMap.det_id, mul_one]
  norm_num

theorem negLin_mem_orthogonalGroup : negLin ∈ q3.orthogonalGroup := by
  intro v
  exact Q3_neg v

theorem detHom_negLin : detHom negLin = 1 := by
  apply Units.ext
  have h1 : ((detHom negLin : (ZMod 3)ˣ) : ZMod 3) =
      LinearMap.det (negLin : (Fin 4 → ZMod 3) →ₗ[ZMod 3] (Fin 4 → ZMod 3)) :=
    LinearEquiv.coe_det _
  rw [h1]
  have h2 : (negLin : (Fin 4 → ZMod 3) →ₗ[ZMod 3] (Fin 4 → ZMod 3)) = -LinearMap.id := rfl
  rw [h2, det_neg_id]
  rfl

theorem spinorSign_negLin : spinorSign negLin = 1 := by
  rw [spinorSign_apply, negLin_toEquiv, sign_negPerm]

/-- **The `F₃⁴` test case**: the negation lies in `Ω = O ⊓ ker det ⊓ ker sn`. -/
theorem negLin_mem_Omega : negLin ∈ q3.Omega :=
  (q3.mem_Omega_iff_of_mem negLin_mem_orthogonalGroup).mpr ⟨detHom_negLin, spinorSign_negLin⟩

/-- The coordinate swap `x₁ ↔ x₂` as a function on `F₃⁴`. -/
def swap12Fun (x : Fin 4 → ZMod 3) : Fin 4 → ZMod 3 := fun i => x (Equiv.swap 1 2 i)

/-- The coordinate swap `x₁ ↔ x₂` as a permutation of `F₃⁴`. -/
def swap12 : Equiv.Perm (Fin 4 → ZMod 3) where
  toFun := swap12Fun
  invFun := swap12Fun
  left_inv x := by
    funext i
    simp [swap12Fun]
  right_inv x := by
    funext i
    simp [swap12Fun]

@[simp]
theorem swap12_apply (x : Fin 4 → ZMod 3) : swap12 x = swap12Fun x := rfl

/-- The coordinate swap preserves `Q3`. -/
theorem Q3_swap12 (x : Fin 4 → ZMod 3) : Q3 (swap12 x) = Q3 x := by
  have h : ∀ x : Fin 4 → ZMod 3, Q3 (swap12Fun x) = Q3 x := by decide
  exact h x

theorem swap12_mul_self : swap12 * swap12 = 1 := by
  ext x i
  simp [swap12Fun]

theorem swap12_eq_iff (x : Fin 4 → ZMod 3) : swap12 x = x ↔ x 1 = x 2 := by
  have h : ∀ x : Fin 4 → ZMod 3, swap12 x = x ↔ x 1 = x 2 := by decide
  exact h x

theorem card_fixedPoints_swap12 : Fintype.card (Function.fixedPoints swap12) = 27 := by
  rw [card_fixedPoints_eq_filter]
  decide

/-- **An involution with sign `-1`**: the coordinate swap has `(-1)^((81-27)/2) = -1`. -/
theorem sign_swap12 : Equiv.Perm.sign swap12 = -1 := by
  rw [sign_involution swap12 swap12_mul_self, card_fixedPoints_swap12, card_fin4_zmod3]
  decide

end F3Fourth

end GaloisGroups.E2E.Primitive.PaperCore.AffineKernels
