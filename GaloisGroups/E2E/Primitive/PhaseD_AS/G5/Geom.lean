import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Defs
import GaloisGroups.E2E.Primitive.ClassicalCertPart4

/-!
# Family `G5` Symplectic Geometry & Verifier Soundness (`GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Geom`)

Proves:
1. Verified finite-field structure `fieldOfVerifyTable` and alternating form `stdSympEven`.
2. `mem_gammaSp_of_preserves_perp`, `psp_le_of_primitive_pgammaSp` (QRH-free via
   `ClassicalCertPart4.psp_cert_of_aschbacher`), `mem_sup_span_iff_perp`, `onLine_iff_forall_perp`.
3. `VerifiedSympGeom` and `verifySympSpaceB_geom`.
-/

set_option autoImplicit false
set_option warn.classDefReducibility false

noncomputable section

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E
open GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry

open scoped LinearAlgebra.Projectivization

/-! ## 1. Verified finite field, standard alternating form, and `Aschbacher (Sp)` bridge -/

/-- Wrapper type carrying a verified computable field table without `Fin` typeclass diamonds. -/
structure FinF (q : ℕ) where
  val : Fin q
deriving DecidableEq

instance {q : ℕ} : Fintype (FinF q) :=
  Fintype.ofEquiv (Fin q) ⟨FinF.mk, FinF.val, fun ⟨_, _⟩ => rfl, fun _ => rfl⟩

/-- `FinF q` is equivalent to `Fin q`. -/
def finFEquiv (q : ℕ) : FinF q ≃ Fin q where
  toFun := FinF.val
  invFun := FinF.mk
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_finF (q : ℕ) : Fintype.card (FinF q) = q := by
  rw [Fintype.card_congr (finFEquiv q), Fintype.card_fin]

/-- Construct an honest `Field (FinF q)` from `verifyFieldTableB = true`. -/
def fieldOfVerifyTable {q : ℕ} {addT mulT : Fin q → Fin q → Fin q} {zeroQ oneQ : Fin q}
    (hv : verifyFieldTableB q addT mulT zeroQ oneQ = true) :
    Field (FinF q) := by
  classical
  have h01 : (zeroQ != oneQ) = true := by
    simp only [verifyFieldTableB, Bool.and_eq_true] at hv
    exact hv.1.1.1.2
  have hunit : ∀ a : Fin q,
      addT a zeroQ = a ∧ addT zeroQ a = a ∧ addT a a = zeroQ ∧
      mulT a oneQ = a ∧ mulT oneQ a = a ∧ mulT a zeroQ = zeroQ ∧ mulT zeroQ a = zeroQ ∧
      (a = zeroQ ∨ ∃ b : Fin q, mulT a b = oneQ ∧ mulT b a = oneQ) := by
    intro a
    simp only [verifyFieldTableB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.any_eq_true, List.mem_finRange, true_and, true_implies, Bool.or_eq_true,
      beq_iff_eq] at hv
    have ha := hv.1.1.2 a
    exact ⟨ha.1.1.1.1.1.1.1, ha.1.1.1.1.1.1.2, ha.1.1.1.1.1.2, ha.1.1.1.1.2,
      ha.1.1.1.2, ha.1.1.2, ha.1.2, ha.2⟩
  have hcomm : ∀ a b : Fin q, addT a b = addT b a ∧ mulT a b = mulT b a := by
    simp only [verifyFieldTableB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_finRange, true_implies, beq_iff_eq] at hv
    exact hv.1.2
  have hassoc : ∀ a b c : Fin q,
      addT (addT a b) c = addT a (addT b c) ∧
      mulT (mulT a b) c = mulT a (mulT b c) ∧
      mulT a (addT b c) = addT (mulT a b) (mulT a c) := by
    intro a b c
    simp only [verifyFieldTableB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_finRange, true_implies, beq_iff_eq] at hv
    have h := hv.2 a b c
    exact ⟨h.1.1, h.1.2, h.2⟩
  let invF : Fin q → Fin q := fun a =>
    if a = zeroQ then zeroQ
    else match (List.finRange q).find? (fun b => mulT a b == oneQ && mulT b a == oneQ) with
      | some b => b
      | none => zeroQ
  have hinv_spec : ∀ a : Fin q, a ≠ zeroQ → mulT a (invF a) = oneQ ∧ mulT (invF a) a = oneQ := by
    intro a ha
    dsimp only [invF]
    simp only [ha, ↓reduceIte]
    rcases hfind : (List.finRange q).find? (fun b => mulT a b == oneQ && mulT b a == oneQ) with _ | b
    · exfalso
      rcases (hunit a).2.2.2.2.2.2.2 with h0 | ⟨b, h1, h2⟩
      · exact ha h0
      · have hn := List.find?_eq_none.1 hfind b (List.mem_finRange b)
        simp [h1, h2] at hn
    · have hs := List.find?_some hfind
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      exact hs
  letI : Zero (FinF q) := ⟨⟨zeroQ⟩⟩
  letI : One (FinF q) := ⟨⟨oneQ⟩⟩
  letI : Add (FinF q) := ⟨fun a b => ⟨addT a.1 b.1⟩⟩
  letI : Neg (FinF q) := ⟨fun a => a⟩
  letI : Mul (FinF q) := ⟨fun a b => ⟨mulT a.1 b.1⟩⟩
  letI : Inv (FinF q) := ⟨fun a => ⟨invF a.1⟩⟩
  exact
    { add := (· + ·)
      add_assoc := fun a b c => congrArg FinF.mk (hassoc a.1 b.1 c.1).1
      zero := 0
      zero_add := fun a => congrArg FinF.mk (hunit a.1).2.1
      add_zero := fun a => congrArg FinF.mk (hunit a.1).1
      neg := (- ·)
      neg_add_cancel := fun a => congrArg FinF.mk (hunit a.1).2.2.1
      add_comm := fun a b => congrArg FinF.mk (hcomm a.1 b.1).1
      nsmul := nsmulRec
      zsmul := zsmulRec
      mul := (· * ·)
      left_distrib := fun a b c => congrArg FinF.mk (hassoc a.1 b.1 c.1).2.2
      right_distrib := fun a b c => by
        change FinF.mk (mulT (addT a.1 b.1) c.1) = FinF.mk (addT (mulT a.1 c.1) (mulT b.1 c.1))
        exact congrArg FinF.mk (by
          rw [(hcomm (addT a.1 b.1) c.1).2, (hassoc c.1 a.1 b.1).2.2,
            (hcomm c.1 a.1).2, (hcomm c.1 b.1).2])
      zero_mul := fun a => congrArg FinF.mk (hunit a.1).2.2.2.2.2.2.1
      mul_zero := fun a => congrArg FinF.mk (hunit a.1).2.2.2.2.2.1
      mul_assoc := fun a b c => congrArg FinF.mk (hassoc a.1 b.1 c.1).2.1
      one := 1
      one_mul := fun a => congrArg FinF.mk (hunit a.1).2.2.2.2.1
      mul_one := fun a => congrArg FinF.mk (hunit a.1).2.2.2.1
      mul_comm := fun a b => congrArg FinF.mk (hcomm a.1 b.1).2
      inv := (·⁻¹)
      exists_pair_ne := ⟨⟨zeroQ⟩, ⟨oneQ⟩, fun h => by
        have h' : zeroQ = oneQ := congrArg FinF.val h
        exact absurd h' (by rw [← beq_iff_eq]; exact Bool.eq_false_iff.1 (by simpa using h01))⟩
      mul_inv_cancel := fun a ha => congrArg FinF.mk (hinv_spec a.1 (fun h => ha (congrArg FinF.mk h))).1
      inv_zero := congrArg FinF.mk (by change invF zeroQ = zeroQ; simp [invF])
      qsmul := _
      nnqsmul := _ }

private theorem fieldOfVerifyTable_add {q : ℕ} {addT mulT : Fin q → Fin q → Fin q}
    {zeroQ oneQ : Fin q} (hv : verifyFieldTableB q addT mulT zeroQ oneQ = true) (a b : Fin q) :
    let _ : Field (FinF q) := fieldOfVerifyTable hv
    (⟨a⟩ : FinF q) + ⟨b⟩ = ⟨addT a b⟩ := rfl

private theorem fieldOfVerifyTable_mul {q : ℕ} {addT mulT : Fin q → Fin q → Fin q}
    {zeroQ oneQ : Fin q} (hv : verifyFieldTableB q addT mulT zeroQ oneQ = true) (a b : Fin q) :
    let _ : Field (FinF q) := fieldOfVerifyTable hv
    (⟨a⟩ : FinF q) * ⟨b⟩ = ⟨mulT a b⟩ := rfl

private theorem fieldOfVerifyTable_zero {q : ℕ} {addT mulT : Fin q → Fin q → Fin q}
    {zeroQ oneQ : Fin q} (hv : verifyFieldTableB q addT mulT zeroQ oneQ = true) :
    let _ : Field (FinF q) := fieldOfVerifyTable hv
    (0 : FinF q) = ⟨zeroQ⟩ := rfl

private theorem fieldOfVerifyTable_one {q : ℕ} {addT mulT : Fin q → Fin q → Fin q}
    {zeroQ oneQ : Fin q} (hv : verifyFieldTableB q addT mulT zeroQ oneQ = true) :
    let _ : Field (FinF q) := fieldOfVerifyTable hv
    (1 : FinF q) = ⟨oneQ⟩ := rfl

/-- Ring isomorphism `FinF q ≃+* GaloisField 2 f` when `|FinF q| = 2^f`. -/
def finFEquivGaloisField {q f : ℕ} [Field (FinF q)] [CharP (FinF q) 2]
    (hf : 1 ≤ f) (hcard : Fintype.card (FinF q) = 2 ^ f) :
    FinF q ≃+* GaloisField 2 f := by
  let _ : Fintype (GaloisField 2 f) := Fintype.ofFinite _
  exact FiniteField.ringEquivOfCardEq
    (hcard.trans (Fintype.card_eq_nat_card.trans (GaloisField.card 2 f (by omega))).symm)

/-- Standard alternating bilinear form on `Fin (2 * m) → K`. -/
def stdSympEven (K : Type*) [Field K] (m : ℕ) : LinearMap.BilinForm K (Fin (2 * m) → K) :=
  LinearMap.mk₂ K
    (fun x y => ∑ i : Fin m,
      (x ⟨2 * i.1, by omega⟩ * y ⟨2 * i.1 + 1, by omega⟩ -
       x ⟨2 * i.1 + 1, by omega⟩ * y ⟨2 * i.1, by omega⟩))
    (fun x₁ x₂ y => by
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c x y => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun x y₁ y₂ => by
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c x y => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)

theorem stdSympEven_isAlt (K : Type*) [Field K] (m : ℕ) : (stdSympEven K m).IsAlt := by
  intro x
  simp only [stdSympEven, LinearMap.mk₂_apply]
  exact Finset.sum_eq_zero fun i _ => by ring

theorem stdSympEven_nondeg (K : Type*) [Field K] (m : ℕ) :
    (stdSympEven K m).Nondegenerate := by
  have hleft : ∀ x : Fin (2 * m) → K, (∀ y, stdSympEven K m x y = 0) → x = 0 := by
    intro x hx
    ext k
    have hk := k.2
    let i : Fin m := ⟨k.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    have hi2 := i.2
    by_cases hpar : k.1 % 2 = 0
    · let w : Fin (2 * m) → K := Pi.single (⟨2 * i.1 + 1, by dsimp only [i]; omega⟩ : Fin (2 * m)) (1 : K)
      have h1 := hx w
      have hi0 : (⟨2 * i.1, by dsimp only [i]; omega⟩ : Fin (2 * m)) = k :=
        Fin.ext (by dsimp only [i]; omega)
      simp only [stdSympEven, LinearMap.mk₂_apply] at h1
      have hsum : (∑ j : Fin m, (x ⟨2 * j.1, by omega⟩ * w ⟨2 * j.1 + 1, by omega⟩ -
          x ⟨2 * j.1 + 1, by omega⟩ * w ⟨2 * j.1, by omega⟩)) =
          x ⟨2 * i.1, by dsimp only [i]; omega⟩ := by
        rw [Finset.sum_eq_single i]
        · simp [w, Fin.ext_iff]
        · intro j _ hji
          have hne : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
          have h1' : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * i.1 + 1, by dsimp only [i]; omega⟩ :=
            fun h => hne (by have h' : 2 * j.1 + 1 = 2 * i.1 + 1 := congrArg Fin.val h; omega)
          have h2' : (⟨2 * j.1, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * i.1 + 1, by dsimp only [i]; omega⟩ :=
            fun h => by have h' : 2 * j.1 = 2 * i.1 + 1 := congrArg Fin.val h; omega
          simp [w, Pi.single_eq_of_ne h1', Pi.single_eq_of_ne h2']
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum, hi0] at h1
      exact h1
    · let w : Fin (2 * m) → K := Pi.single (⟨2 * i.1, by dsimp only [i]; omega⟩ : Fin (2 * m)) (1 : K)
      have h1 := hx w
      have hi1 : (⟨2 * i.1 + 1, by dsimp only [i]; omega⟩ : Fin (2 * m)) = k :=
        Fin.ext (by dsimp only [i]; omega)
      simp only [stdSympEven, LinearMap.mk₂_apply] at h1
      have hsum : (∑ j : Fin m, (x ⟨2 * j.1, by omega⟩ * w ⟨2 * j.1 + 1, by omega⟩ -
          x ⟨2 * j.1 + 1, by omega⟩ * w ⟨2 * j.1, by omega⟩)) =
          -x ⟨2 * i.1 + 1, by dsimp only [i]; omega⟩ := by
        rw [Finset.sum_eq_single i]
        · simp [w, Fin.ext_iff]
        · intro j _ hji
          have hne : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
          have h1' : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * i.1, by dsimp only [i]; omega⟩ :=
            fun h => by have h' : 2 * j.1 + 1 = 2 * i.1 := congrArg Fin.val h; omega
          have h2' : (⟨2 * j.1, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * i.1, by dsimp only [i]; omega⟩ :=
            fun h => hne (by have h' : 2 * j.1 = 2 * i.1 := congrArg Fin.val h; omega)
          simp [w, Pi.single_eq_of_ne h1', Pi.single_eq_of_ne h2']
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum, hi1, neg_eq_zero] at h1
      exact h1
  refine ⟨hleft, fun y hy => hleft y fun x => ?_⟩
  rw [← LinearMap.BilinForm.IsAlt.neg_eq (stdSympEven_isAlt K m) x y, hy x, neg_zero]

/-- A semilinear bijection `g ∈ ΓL(K, V)` preserving orthogonality `B x y = 0 ↔ B (g x) (g y) = 0`
for a nondegenerate alternating form `B` (`dim V ≥ 2`) lies in `ΓSp(K, V, B)`. -/
theorem mem_gammaSp_of_preserves_perp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : LinearMap.BilinForm K V} (hBalt : B.IsAlt) (hBnd : B.Nondegenerate)
    (hv_ne : ∃ e₀ f₀ : V, B e₀ f₀ = 1)
    {g : Perm V} (hg : g ∈ GammaL K V)
    (hperp : ∀ x y : V, B x y = 0 ↔ B (g x) (g y) = 0) :
    g ∈ GammaSp K V B := by
  obtain ⟨σ, ha, hs⟩ := hg
  obtain ⟨e₀, f₀, hef⟩ := hv_ne
  let B' : LinearMap.BilinForm K V :=
    LinearMap.mk₂ K (fun x y => σ.symm (B (g x) (g y)))
      (fun x₁ x₂ y => by rw [ha, map_add, LinearMap.add_apply, map_add])
      (fun c x y => by
        rw [hs, map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, RingEquiv.symm_apply_apply]; rfl)
      (fun x y₁ y₂ => by rw [ha, map_add, map_add])
      (fun c x y => by
        rw [hs, map_smul, smul_eq_mul, map_mul, RingEquiv.symm_apply_apply]; rfl)
  have hB'perp : ∀ x y : V, B x y = 0 ↔ B' x y = 0 := fun x y => by
    change B x y = 0 ↔ σ.symm (B (g x) (g y)) = 0
    rw [hperp x y]
    exact ⟨fun h => by rw [h, map_zero], fun h => σ.symm.injective (by simpa using h)⟩
  have hpair_prop : ∀ u : V, ∃ lam : K, ∀ y : V, B' u y = lam * B u y := by
    intro u
    by_cases hu : u = 0
    · subst hu; exact ⟨1, fun y => by simp [B']⟩
    · have hne0 : ∃ y₀ : V, B u y₀ ≠ 0 := by
        by_contra h; push Not at h; exact hu (hBnd.1 u h)
      obtain ⟨y₀, hy₀⟩ := hne0
      refine ⟨B' u y₀ / B u y₀, fun y => ?_⟩
      let z := y - (B u y / B u y₀) • y₀
      have hz : B u z = 0 := by
        simp only [z, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hy₀, sub_self]
      have hz' : B' u z = 0 := (hB'perp u z).1 hz
      simp only [z, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hz'
      rw [hz']; field_simp [hy₀]
  choose lam hlam using hpair_prop
  let c₀ : K := lam e₀
  have hc0 : c₀ ≠ 0 := by
    intro h0
    have := hlam e₀ f₀
    rw [show lam e₀ = c₀ from rfl, h0, zero_mul] at this
    have hb0 : B e₀ f₀ = 0 := (hB'perp e₀ f₀).2 this
    rw [hef] at hb0
    exact one_ne_zero hb0
  have hB'_eq : ∀ x y : V, B' x y = c₀ * B x y := by
    intro x y
    have hlam_eq : ∀ u : V, B u e₀ ≠ 0 → lam u = c₀ := by
      intro u hue
      have h1 := hlam u e₀
      have h2 := hlam e₀ u
      have halt_u : B u e₀ = - B e₀ u := (LinearMap.BilinForm.IsAlt.neg_eq hBalt e₀ u).symm
      have halt'_u : B' u e₀ = - B' e₀ u := by
        change σ.symm (B (g u) (g e₀)) = - σ.symm (B (g e₀) (g u))
        rw [(LinearMap.BilinForm.IsAlt.neg_eq hBalt (g e₀) (g u)).symm, map_neg]
      rw [h1, h2, halt_u] at halt'_u
      have hue' : B e₀ u ≠ 0 := fun h => hue (halt_u.trans (by rw [h, neg_zero]))
      exact mul_right_cancel₀ hue' (by linear_combination -halt'_u)
    by_cases hxe : B x e₀ ≠ 0
    · rw [hlam x y, hlam_eq x hxe]
    · push Not at hxe
      have hfx : B (f₀ + x) e₀ ≠ 0 := by
        rw [map_add, LinearMap.add_apply, hxe, add_zero,
          (LinearMap.BilinForm.IsAlt.neg_eq hBalt e₀ f₀).symm, hef]
        exact neg_ne_zero.2 one_ne_zero
      have hlam_f : lam f₀ = c₀ :=
        hlam_eq f₀ (by
          rw [(LinearMap.BilinForm.IsAlt.neg_eq hBalt e₀ f₀).symm, hef]
          exact neg_ne_zero.2 one_ne_zero)
      have hlam_fx : lam (f₀ + x) = c₀ := hlam_eq (f₀ + x) hfx
      have hadd := congrArg (· y) (map_add B' f₀ x)
      change B' (f₀ + x) y = B' f₀ y + B' x y at hadd
      rw [hlam (f₀ + x) y, hlam f₀ y, hlam x y, hlam_fx, hlam_f, map_add,
        LinearMap.add_apply, mul_add] at hadd
      have hclean : c₀ * B x y = lam x * B x y := by linear_combination hadd
      rw [hlam x y, ← hclean]
  refine ⟨σ, σ c₀, by simpa using hc0, ha, hs, fun x y => ?_⟩
  have h := congrArg σ (hB'_eq x y)
  simpa [B', map_mul] using h

/-- Projective `Aschbacher` certification in `PΓSp_{2m}(2^f)` for `2 ≤ f`, `5 ≤ m`,
`IsPreprimitive H (ℙ (GaloisField 2 f) (Fin (2 * m) → GaloisField 2 f))`, and `[2m]_q^8 < |H|`. -/
theorem psp_le_of_primitive_pgammaSp (hPrimLit : PrimitiveLiterature)
    {f m : ℕ} (hf2 : 2 ≤ f) (hm5 : 5 ≤ m)
    (B : LinearMap.BilinForm (GaloisField 2 f) (Fin (2 * m) → GaloisField 2 f))
    (hBa : B.IsAlt) (hBnd : B.Nondegenerate)
    (H : Subgroup (Perm (ℙ (GaloisField 2 f) (Fin (2 * m) → GaloisField 2 f))))
    (hH_le : H ≤ PGammaSp (GaloisField 2 f) (Fin (2 * m) → GaloisField 2 f) B)
    (hH_prim : IsPreprimitive H (ℙ (GaloisField 2 f) (Fin (2 * m) → GaloisField 2 f)))
    (hH_big : Nat.card (ℙ (GaloisField 2 f) (Fin (2 * m) → GaloisField 2 f)) ^ 8 < Nat.card H) :
    PSp (GaloisField 2 f) (Fin (2 * m) → GaloisField 2 f) B ≤ H := by
  rcases psp_cert_of_aschbacher hPrimLit 2 f (2 * m) B (by omega) (by omega) hBa hBnd H
      hH_le hH_prim hH_big with hpsp | hc3
  · exact hpsp
  · exact absurd hH_prim (not_isPreprimitive_of_preservesC3FieldExt H hc3)

/-- Pointwise span criterion for a nondegenerate bilinear form on a finite-dimensional space:
`z ∈ K ∙ x ⊔ K ∙ y` iff `B x w = 0 → B y w = 0 → B z w = 0` for all `w`. -/
theorem mem_sup_span_iff_perp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {B : LinearMap.BilinForm K V} (hBnd : B.Nondegenerate)
    (x y z : V) :
    z ∈ (K ∙ x) ⊔ (K ∙ y) ↔ ∀ w : V, B x w = 0 → B y w = 0 → B z w = 0 := by
  classical
  constructor
  · intro hz w hxw hyw
    obtain ⟨a, b, rfl⟩ := mem_span_sup_iff.1 hz
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hxw, hyw, mul_zero, add_zero]
  · intro hall
    by_contra hnot
    let toDual : V ≃ₗ[K] Module.Dual K V := B.toDual hBnd
    let W : Submodule K (Module.Dual K V) := (K ∙ toDual x) ⊔ (K ∙ toDual y)
    have hnotD : toDual z ∉ W := by
      intro hzW
      obtain ⟨a, b, hab⟩ := mem_span_sup_iff.1 hzW
      have hz_eq : z = a • x + b • y := toDual.injective (by simp [hab])
      exact hnot (hz_eq ▸ mem_span_sup_iff.2 ⟨a, b, rfl⟩)
    have hneQ : W.mkQ (toDual z) ≠ 0 := fun h0 =>
      hnotD ((Submodule.Quotient.mk_eq_zero W).1 h0)
    let L₀ : (K ∙ W.mkQ (toDual z)) →ₗ[K] K :=
      ((LinearEquiv.toSpanNonzeroSingleton K _ (W.mkQ (toDual z)) hneQ).symm :
        (K ∙ W.mkQ (toDual z)) →ₗ[K] K)
    obtain ⟨η, hη⟩ := LinearMap.exists_extend L₀
    let Λ : Module.Dual K (Module.Dual K V) := η.comp W.mkQ
    let w : V := (Module.evalEquiv K V).symm Λ
    have hw_ev : ∀ φ : Module.Dual K V, φ w = Λ φ := fun φ =>
      LinearMap.congr_fun ((Module.evalEquiv K V).apply_symm_apply Λ) φ
    have hxw : B x w = 0 := by
      rw [← LinearMap.BilinForm.toDual_def hBnd]
      change toDual x w = 0
      rw [hw_ev]
      change η (Submodule.Quotient.mk (toDual x)) = 0
      rw [(Submodule.Quotient.mk_eq_zero W).2 (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)),
        map_zero]
    have hyw : B y w = 0 := by
      rw [← LinearMap.BilinForm.toDual_def hBnd]
      change toDual y w = 0
      rw [hw_ev]
      change η (Submodule.Quotient.mk (toDual y)) = 0
      rw [(Submodule.Quotient.mk_eq_zero W).2 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)),
        map_zero]
    have hzw : B z w = 1 := by
      rw [← LinearMap.BilinForm.toDual_def hBnd]
      change toDual z w = 1
      rw [hw_ev]
      change η ((K ∙ W.mkQ (toDual z)).subtype ⟨W.mkQ (toDual z), Submodule.mem_span_singleton_self _⟩) = 1
      rw [← LinearMap.comp_apply, hη]
      change ((LinearEquiv.toSpanNonzeroSingleton K _ (W.mkQ (toDual z)) hneQ).symm
        ⟨W.mkQ (toDual z), Submodule.mem_span_singleton_self _⟩ : K) = 1
      rw [show (⟨W.mkQ (toDual z), Submodule.mem_span_singleton_self _⟩ : K ∙ W.mkQ (toDual z)) =
        LinearEquiv.toSpanNonzeroSingleton K _ (W.mkQ (toDual z)) hneQ 1 from
          Subtype.ext (one_smul K (W.mkQ (toDual z))).symm]
      exact (LinearEquiv.toSpanNonzeroSingleton K _ (W.mkQ (toDual z)) hneQ).symm_apply_apply 1
    exact one_ne_zero ((hall w hxw hyw).symm.trans hzw).symm

/-- Projective `OnLine a b c` iff every point orthogonal to `a` and `b` is orthogonal to `c`. -/
theorem onLine_iff_forall_perp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {B : LinearMap.BilinForm K V} (hBnd : B.Nondegenerate)
    (a b c : ℙ K V) :
    OnLine a b c ↔ ∀ w : ℙ K V, B a.rep w.rep = 0 → B b.rep w.rep = 0 → B c.rep w.rep = 0 := by
  have hsub : ∀ p : ℙ K V, p.submodule = K ∙ p.rep := fun p => by
    conv_lhs => rw [← Projectivization.mk_rep p]
    rfl
  change c.submodule ≤ a.submodule ⊔ b.submodule ↔ _
  rw [hsub a, hsub b, hsub c, Submodule.span_singleton_le_iff_mem, mem_sup_span_iff_perp hBnd]
  constructor
  · intro h w hwa hwb; exact h w.rep hwa hwb
  · intro h w hwa hwb
    by_cases hw0 : w = 0
    · subst hw0; simp
    · obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff K w (Projectivization.mk K w hw0).rep
        hw0 (Projectivization.rep_ne_zero _)).1 (Projectivization.mk_rep _).symm
      have hw' : w = (u : K) • (Projectivization.mk K w hw0).rep := hu.symm
      conv_lhs => arg 2; rw [hw']
      rw [map_smul, smul_eq_mul, mul_eq_zero]
      right
      exact h (Projectivization.mk K w hw0)
        (by
          have h1 : B a.rep w = (u : K) * B a.rep (Projectivization.mk K w hw0).rep := by
            conv_lhs => arg 2; rw [hw']
            rw [map_smul, smul_eq_mul]
          rw [hwa] at h1; exact (mul_eq_zero.1 h1.symm).resolve_left u.ne_zero)
        (by
          have h1 : B b.rep w = (u : K) * B b.rep (Projectivization.mk K w hw0).rep := by
            conv_lhs => arg 2; rw [hw']
            rw [map_smul, smul_eq_mul]
          rw [hwb] at h1; exact (mul_eq_zero.1 h1.symm).resolve_left u.ne_zero)

/-! ## 2. `VerifiedSympGeom` and `verifySympSpaceB_geom` -/

/-- Packaged geometry verified by `verifySympSpaceB`. -/
structure VerifiedSympGeom (n M : ℕ) (perp : Fin M → Fin M → Bool)
    (line : Fin M → Fin M → Fin M → Bool) (S : SympSpaceData M) where
  f_S : ℕ
  hf_S : 2 ≤ f_S
  hq_S : S.q = 2 ^ f_S
  hm_S : 5 ≤ S.m
  hMn : M ≤ n
  hM_card : M = (S.q ^ (2 * S.m) - 1) / (S.q - 1)
  hft : verifyFieldTableB S.q S.addT S.mulT S.zeroQ S.oneQ = true
  instField : Field (FinF S.q)
  instCharP : CharP (FinF S.q) 2
  eF : FinF S.q ≃+* GaloisField 2 f_S
  haddT : ∀ a b : Fin S.q, (eF ⟨S.addT a b⟩ : GaloisField 2 f_S) = eF ⟨a⟩ + eF ⟨b⟩
  hmulT : ∀ a b : Fin S.q, (eF ⟨S.mulT a b⟩ : GaloisField 2 f_S) = eF ⟨a⟩ * eF ⟨b⟩
  hzeroQ : (eF ⟨S.zeroQ⟩ : GaloisField 2 f_S) = 0
  honeQ : (eF ⟨S.oneQ⟩ : GaloisField 2 f_S) = 1
  h01 : S.zeroQ ≠ S.oneQ
  ι : Fin M ≃ ℙ (GaloisField 2 f_S) (Fin (2 * S.m) → GaloisField 2 f_S)
  hcvec : ∀ x : Fin M, ∃ c : (GaloisField 2 f_S)ˣ,
    (c : GaloisField 2 f_S) • (fun k => eF ⟨S.cvec x k⟩) = (ι x).rep
  hperp : ∀ x y : Fin M, perp x y = true ↔
    stdSympEven (GaloisField 2 f_S) S.m (ι x).rep (ι y).rep = 0
  hline : ∀ x y z : Fin M, line x y z = true ↔ OnLine (ι x) (ι y) (ι z)
  hp0 : ι S.p0 = Projectivization.mk (GaloisField 2 f_S)
    (fun k => if k.1 = 0 then 1 else 0) (fun h => one_ne_zero (α := GaloisField 2 f_S)
      (by simpa using congrFun h ⟨0, by omega⟩))
  hq0 : ι S.q0 = Projectivization.mk (GaloisField 2 f_S)
    (fun k => if k.1 = 1 then 1 else 0) (fun h => one_ne_zero (α := GaloisField 2 f_S)
      (by simpa using congrFun h ⟨1, by omega⟩))
  hfind : ∀ (v : Fin (2 * S.m) → Fin S.q) (hv : ∃ k, v k ≠ S.zeroQ),
    ι (findPointOfVec S v) = Projectivization.mk (GaloisField 2 f_S)
      (fun k => eF ⟨v k⟩) (fun h0 => by
        obtain ⟨k, hk⟩ := hv
        apply hk
        have hvk0 : (eF ⟨v k⟩ : GaloisField 2 f_S) = 0 := congrFun h0 k
        rw [← hzeroQ] at hvk0
        exact congrArg FinF.val (eF.injective hvk0))

/-- Cardinality formula `|ℙ(K^d)| * (|K| - 1) = |K|^d - 1`. -/
theorem card_projectivization_mul (K : Type*) [Field K] [Fintype K] [DecidableEq K] (d : ℕ) :
    Nat.card (ℙ K (Fin d → K)) * (Fintype.card K - 1) = Fintype.card K ^ d - 1 := by
  let V := Fin d → K
  have hposV : (Finset.univ.filter fun v : V => v ≠ 0).card = Fintype.card K ^ d - 1 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin]
  let f_nz : (ℙ K V × Kˣ) → {v : V // v ≠ 0} := fun ⟨P, c⟩ =>
    ⟨(c : K) • P.rep, smul_ne_zero c.ne_zero P.rep_ne_zero⟩
  have hf_bij : Function.Bijective f_nz := by
    refine ⟨?_, ?_⟩
    · rintro ⟨P₁, c₁⟩ ⟨P₂, c₂⟩ h
      have hv : (c₁ : K) • P₁.rep = (c₂ : K) • P₂.rep := congrArg Subtype.val h
      have hP : P₁ = P₂ := by
        rw [← Projectivization.mk_rep P₁, ← Projectivization.mk_rep P₂]
        exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨c₁⁻¹ * c₂, by
          rw [Units.smul_def, Units.val_mul, Units.val_inv_eq_inv_val, mul_smul,
            ← hv, inv_smul_smul₀ c₁.ne_zero]⟩
      subst hP
      have hc : c₁ = c₂ := Units.ext (smul_left_injective K P₁.rep_ne_zero hv)
      subst hc; rfl
    · rintro ⟨v, hv⟩
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K v _ hv (Projectivization.rep_ne_zero _)).1
        (Projectivization.mk_rep (Projectivization.mk K v hv)).symm
      exact ⟨(Projectivization.mk K v hv, c), Subtype.ext hc⟩
  have hc1 : Nat.card (ℙ K V × Kˣ) = Nat.card {v : V // v ≠ 0} :=
    Nat.card_congr (Equiv.ofBijective f_nz hf_bij)
  rw [Nat.card_prod, Nat.card_units, Nat.card_eq_fintype_card (α := K)] at hc1
  rw [hc1, Nat.card_eq_fintype_card, Fintype.card_subtype, hposV]

/-- Extract `VerifiedSympGeom` from `verifySympSpaceB = true`. -/
theorem verifySympSpaceB_geom {n M : ℕ} {perp : Fin M → Fin M → Bool}
    {line : Fin M → Fin M → Fin M → Bool} {S : SympSpaceData M}
    (hv : verifySympSpaceB n M perp line S = true) :
    Nonempty (VerifiedSympGeom n M perp line S) := by
  classical
  have hv0 := hv
  simp only [verifySympSpaceB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, List.mem_finRange, true_implies, beq_iff_eq, bne_iff_ne, ne_eq] at hv0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hm5, hMn⟩, hM_card⟩, hft⟩, hcvec_p0⟩, hcvec_q0⟩, hnz⟩, hcollin⟩, hperpB⟩, hlineB⟩ := hv0
  have hft0 := hft
  simp only [verifyFieldTableB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, beq_iff_eq] at hft0
  obtain ⟨⟨⟨⟨⟨⟨hq4, hpow⟩, hlog2⟩, h01_b⟩, hunit⟩, _⟩, _⟩ := hft0
  have h01 : S.zeroQ ≠ S.oneQ := fun h => by simp [h] at h01_b
  let instF : Field (FinF S.q) := fieldOfVerifyTable hft
  have hchar2 : CharP (FinF S.q) 2 := by
    refine ⟨fun k => ?_⟩
    have h2 : (2 : FinF S.q) = 0 := by
      have h11 : (1 : FinF S.q) + 1 = 0 := congrArg FinF.mk (hunit S.oneQ).1.1.1.1.1.2
      rwa [← two_mul, mul_one] at h11
    constructor
    · intro hk
      by_contra hnot
      have hdiv : k = 2 * (k / 2) + 1 := by omega
      rw [hdiv, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul, zero_add, Nat.cast_one] at hk
      exact one_ne_zero hk
    · rintro ⟨t, rfl⟩
      rw [Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul]
  let f_S := Nat.log 2 S.q
  have hcardF : Fintype.card (FinF S.q) = 2 ^ f_S := (card_finF S.q).trans hpow.symm
  let eF := finFEquivGaloisField (by omega : 1 ≤ f_S) hcardF
  let K₀ := GaloisField 2 f_S
  let _ : Fintype K₀ := Fintype.ofFinite K₀
  let V₀ := Fin (2 * S.m) → K₀
  let vecOf : Fin M → V₀ := fun x k => eF ⟨S.cvec x k⟩
  have hvec_nz : ∀ x : Fin M, vecOf x ≠ 0 := fun x h0 => by
    obtain ⟨i, -, hi⟩ := hnz x
    apply hi
    have h1 := congrArg eF.symm (congrFun h0 i)
    change eF.symm (eF ⟨S.cvec x i⟩) = eF.symm 0 at h1
    rw [map_zero, RingEquiv.symm_apply_apply] at h1
    exact congrArg FinF.val (h1.trans (rfl : (⟨S.zeroQ⟩ : FinF S.q) = 0))
  let ι₀ : Fin M → ℙ K₀ V₀ := fun x => Projectivization.mk K₀ (vecOf x) (hvec_nz x)
  have hcollin_iff : ∀ u v : Fin (2 * S.m) → Fin S.q, (∃ k, u k ≠ S.zeroQ) →
      (collinFin S.addT S.mulT S.zeroQ u v = true ↔
        ∃ c : K₀, c ≠ 0 ∧ (fun k => eF ⟨v k⟩) = c • (fun k => eF ⟨u k⟩)) := by
    intro u v hu_nz
    unfold collinFin
    rcases hfind : (List.finRange (2 * S.m)).find? (fun i => u i != S.zeroQ) with _ | i0
    · exfalso
      obtain ⟨k, hk⟩ := hu_nz
      have := List.find?_eq_none.1 hfind k (List.mem_finRange k)
      simp [hk] at this
    · have hi0_ne : u i0 ≠ S.zeroQ := by simpa [bne_iff_ne] using List.find?_some hfind
      have hui0 : (eF ⟨u i0⟩ : K₀) ≠ 0 := fun h0 => hi0_ne (by
        have h1 := congrArg (fun z => (eF.symm z).1) h0
        rw [map_zero, RingEquiv.symm_apply_apply] at h1
        exact h1.trans (congrArg FinF.val (rfl : (0 : FinF S.q) = ⟨S.zeroQ⟩)))
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_finRange,
        true_implies, beq_iff_eq]
      constructor
      · rintro ⟨hvi0, hall⟩
        have hv_nz : (eF ⟨v i0⟩ : K₀) ≠ 0 := fun h0 => hvi0 (by
          have h1 := congrArg (fun z => (eF.symm z).1) h0
          rw [map_zero, RingEquiv.symm_apply_apply] at h1
          exact h1.trans (congrArg FinF.val (rfl : (0 : FinF S.q) = ⟨S.zeroQ⟩)))
        refine ⟨eF ⟨v i0⟩ / eF ⟨u i0⟩, div_ne_zero hv_nz hui0, funext fun k => ?_⟩
        have hk := congrArg (fun z : Fin S.q => (eF ⟨z⟩ : K₀)) (hall k)
        change eF (⟨v i0⟩ * ⟨u k⟩) = eF (⟨u i0⟩ * ⟨v k⟩) at hk
        rw [map_mul, map_mul] at hk
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp [hui0]; rw [mul_comm (eF ⟨v k⟩) _, ← hk, mul_comm]
      · rintro ⟨c, hc, hvec⟩
        have hi0_eq := congrFun hvec i0
        simp only [Pi.smul_apply, smul_eq_mul] at hi0_eq
        have hvi0 : v i0 ≠ S.zeroQ := fun h0 => by
          have : eF ⟨v i0⟩ = 0 := by rw [h0]; exact map_zero eF
          rw [this] at hi0_eq
          exact (mul_ne_zero hc hui0) hi0_eq.symm
        refine ⟨hvi0, fun k => ?_⟩
        have hk_eq := congrFun hvec k
        simp only [Pi.smul_apply, smul_eq_mul] at hk_eq
        have hmul' : eF (⟨v i0⟩ * ⟨u k⟩) = eF (⟨u i0⟩ * ⟨v k⟩) := by
          rw [map_mul, map_mul, hi0_eq, hk_eq]; ring
        exact congrArg FinF.val (eF.injective hmul')
  have hinj_ι0 : Function.Injective ι₀ := by
    intro x y hxy
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K₀ (vecOf y) (vecOf x) (hvec_nz y) (hvec_nz x)).1 hxy.symm
    exact beq_iff_eq.1 ((hcollin x y).trans (by
      obtain ⟨i0, -, hi0⟩ := hnz x
      exact (hcollin_iff (S.cvec x) (S.cvec y) ⟨i0, hi0⟩).2 ⟨c.1, c.ne_zero, hc.symm⟩))
  have hcard_PG : Nat.card (ℙ K₀ V₀) = M := by
    have hcardK0 : Fintype.card K₀ = S.q := (Fintype.card_congr eF.toEquiv).symm.trans (card_finF S.q)
    have hmul := card_projectivization_mul K₀ (2 * S.m)
    rw [hcardK0] at hmul
    exact (Nat.eq_div_of_mul_eq_left (by omega : S.q - 1 ≠ 0) hmul).trans hM_card.symm
  let _ : Finite (ℙ K₀ V₀) := Finite.of_injective (fun P : ℙ K₀ V₀ => P.rep) fun P₁ P₂ h => by
    rw [← Projectivization.mk_rep P₁, ← Projectivization.mk_rep P₂]; congr 1
  let _ : Fintype (ℙ K₀ V₀) := Fintype.ofFinite _
  let ι : Fin M ≃ ℙ K₀ V₀ := Equiv.ofBijective ι₀ ((Fintype.bijective_iff_injective_and_card ι₀).2
    ⟨hinj_ι0, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard_PG]⟩)
  have hrep_ι : ∀ x : Fin M, ∃ c : K₀ˣ, (c : K₀) • vecOf x = (ι x).rep := fun x =>
    (Projectivization.mk_eq_mk_iff K₀ (ι x).rep (vecOf x)
      (Projectivization.rep_ne_zero _) (hvec_nz x)).1 (Projectivization.mk_rep (ι x))
  have hB_vec : ∀ x y : Fin M,
      eF ⟨stdSympFin S.addT S.mulT S.zeroQ S.m (S.cvec x) (S.cvec y)⟩ =
        stdSympEven K₀ S.m (vecOf x) (vecOf y) := by
    intro x y
    unfold stdSympFin stdSympEven
    simp only [LinearMap.mk₂_apply]
    have hfold : ∀ (l : List (Fin S.m)) (acc : Fin S.q),
        eF ⟨l.foldl (fun a i =>
          let i0 : Fin (2 * S.m) := ⟨2 * i.1, by omega⟩
          let i1 : Fin (2 * S.m) := ⟨2 * i.1 + 1, by omega⟩
          S.addT a (S.addT (S.mulT (S.cvec x i0) (S.cvec y i1))
            (S.mulT (S.cvec x i1) (S.cvec y i0)))) acc⟩ =
        eF ⟨acc⟩ + (l.map fun i =>
          vecOf x ⟨2 * i.1, by omega⟩ * vecOf y ⟨2 * i.1 + 1, by omega⟩ -
          vecOf x ⟨2 * i.1 + 1, by omega⟩ * vecOf y ⟨2 * i.1, by omega⟩).sum := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons hd tl ih =>
        intro acc
        rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
        have h2 : (2 : K₀) = 0 := CharP.cast_eq_zero K₀ 2
        have hneg : ∀ a : K₀, -a = a := fun a => by
          have : a + a = 0 := by rw [← two_mul, h2, zero_mul]
          exact (eq_neg_of_add_eq_zero_left this).symm
        have hadd1 : ∀ a b, (eF ⟨S.addT a b⟩ : K₀) = eF ⟨a⟩ + eF ⟨b⟩ := fun a b => by
          rw [← fieldOfVerifyTable_add hft a b, map_add]
        have hmul1 : ∀ a b, (eF ⟨S.mulT a b⟩ : K₀) = eF ⟨a⟩ * eF ⟨b⟩ := fun a b => by
          rw [← fieldOfVerifyTable_mul hft a b, map_mul]
        rw [hadd1, hadd1, hmul1, hmul1, sub_eq_add_neg, hneg]
        change eF ⟨acc⟩ + (vecOf x ⟨2 * hd.1, by omega⟩ * vecOf y ⟨2 * hd.1 + 1, by omega⟩ +
          vecOf x ⟨2 * hd.1 + 1, by omega⟩ * vecOf y ⟨2 * hd.1, by omega⟩) + _ = _
        ring
    rw [hfold (List.finRange S.m) S.zeroQ]
    have hz : (eF ⟨S.zeroQ⟩ : K₀) = 0 := by rw [← fieldOfVerifyTable_zero hft, map_zero]
    rw [hz, zero_add, ← Fin.sum_univ_def]
  refine ⟨⟨f_S, hlog2, hpow.symm, hm5, hMn, hM_card, hft, instF, hchar2, eF,
    fun a b => by rw [← fieldOfVerifyTable_add hft a b, map_add],
    fun a b => by rw [← fieldOfVerifyTable_mul hft a b, map_mul],
    by rw [← fieldOfVerifyTable_zero hft, map_zero],
    by rw [← fieldOfVerifyTable_one hft, map_one], h01,
    ι, hrep_ι, fun x y => ?_, fun x y z => ?_, ?_, ?_, ?_⟩⟩
  · rw [hperpB x y]
    obtain ⟨cx, hcx⟩ := hrep_ι x
    obtain ⟨cy, hcy⟩ := hrep_ι y
    have hzeq : (stdSympFin S.addT S.mulT S.zeroQ S.m (S.cvec x) (S.cvec y) = S.zeroQ) ↔
        stdSympEven K₀ S.m (vecOf x) (vecOf y) = 0 := by
      rw [← hB_vec x y]
      have hz : (⟨S.zeroQ⟩ : FinF S.q) = 0 := (fieldOfVerifyTable_zero hft).symm
      constructor
      · intro h; rw [h, hz]; exact map_zero eF
      · intro h
        have := congrArg (fun z => (eF.symm z).1) h
        rw [map_zero, RingEquiv.symm_apply_apply] at this
        exact this.trans (congrArg FinF.val hz)
    rw [beq_iff_eq, hzeq, ← hcx, ← hcy, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
    exact ⟨fun h => by rw [h, mul_zero, mul_zero],
      fun h => (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left cx.ne_zero)).resolve_left cy.ne_zero⟩
  · rw [hlineB x y z]
    obtain ⟨ix, -, hix⟩ := hnz z
    have hc1 := hcollin_iff (S.cvec z) (S.cvec x) ⟨ix, hix⟩
    have hc2 := hcollin_iff (S.cvec z) (S.cvec y) ⟨ix, hix⟩
    simp only [onLineFin, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and]
    constructor
    · rintro ((hx | hy) | ⟨t, ht⟩)
      · rw [hc1] at hx; obtain ⟨c, hc, hvec⟩ := hx
        have : ι z = ι x := (Projectivization.mk_eq_mk_iff K₀ (vecOf z) (vecOf x) (hvec_nz z) (hvec_nz x)).2
          ⟨(Units.mk0 c hc)⁻¹, by
            have := congrArg (c⁻¹ • ·) hvec
            simpa [vecOf, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0,
              smul_smul, inv_mul_cancel₀ hc] using this⟩
        rw [this]; exact le_sup_left
      · rw [hc2] at hy; obtain ⟨c, hc, hvec⟩ := hy
        have : ι z = ι y := (Projectivization.mk_eq_mk_iff K₀ (vecOf z) (vecOf y) (hvec_nz z) (hvec_nz y)).2
          ⟨(Units.mk0 c hc)⁻¹, by
            have := congrArg (c⁻¹ • ·) hvec
            simpa [vecOf, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0,
              smul_smul, inv_mul_cancel₀ hc] using this⟩
        rw [this]; exact le_sup_right
      · obtain ⟨c, hc, hct⟩ := (hcollin_iff (S.cvec z) _ ⟨ix, hix⟩).1 ht
        have hsum : vecOf x + eF ⟨t⟩ • vecOf y = c • vecOf z := by
          ext k
          have hctk := congrFun hct k
          change vecOf x k + (eF ⟨t⟩ : K₀) * vecOf y k = c * vecOf z k
          rw [show vecOf x k + (eF ⟨t⟩ : K₀) * vecOf y k =
              eF ⟨S.addT (S.cvec x k) (S.mulT t (S.cvec y k))⟩ by
            rw [← fieldOfVerifyTable_add hft, map_add, ← fieldOfVerifyTable_mul hft, map_mul]]
          exact hctk
        change (ι z).submodule ≤ (ι x).submodule ⊔ (ι y).submodule
        simp only [ι, Equiv.ofBijective_apply, ι₀, Projectivization.submodule_mk,
          Submodule.span_singleton_le_iff_mem]
        exact mem_span_sup_iff.2 ⟨c⁻¹ * 1, c⁻¹ * eF ⟨t⟩, by
          rw [← smul_smul, ← smul_smul, ← smul_add, one_smul]
          change c⁻¹ • (vecOf x + (eF ⟨t⟩ : K₀) • vecOf y) = vecOf z
          rw [hsum, inv_smul_smul₀ hc]⟩
    · intro hon
      change (ι z).submodule ≤ (ι x).submodule ⊔ (ι y).submodule at hon
      simp only [ι, Equiv.ofBijective_apply, ι₀, Projectivization.submodule_mk,
        Submodule.span_singleton_le_iff_mem] at hon
      obtain ⟨sx, sy, hlin⟩ := mem_span_sup_iff.1 hon
      by_cases hsx : sx = 0
      · subst hsx; rw [zero_smul, zero_add] at hlin
        have hsy : sy ≠ 0 := fun h => hvec_nz z (by rw [← hlin, h, zero_smul])
        left; right; rw [hc2]; exact ⟨sy⁻¹, inv_ne_zero hsy, by
          rw [show (fun k => (eF ⟨S.cvec z k⟩ : K₀)) = vecOf z from rfl, ← hlin, inv_smul_smul₀ hsy]⟩
      · by_cases hsy : sy = 0
        · subst hsy; rw [zero_smul, add_zero] at hlin
          left; left; rw [hc1]; exact ⟨sx⁻¹, inv_ne_zero hsx, by
            rw [show (fun k => (eF ⟨S.cvec z k⟩ : K₀)) = vecOf z from rfl, ← hlin, inv_smul_smul₀ hsx]⟩
        · right
          let t : Fin S.q := (eF.symm (sy / sx)).1
          refine ⟨t, (hcollin_iff (S.cvec z) _ ⟨ix, hix⟩).2 ⟨sx⁻¹, inv_ne_zero hsx, ?_⟩⟩
          have het : (eF ⟨t⟩ : K₀) = sy / sx := eF.apply_symm_apply _
          ext k
          have hk : sx * vecOf x k + sy * vecOf y k = vecOf z k := congrFun hlin k
          change eF ⟨S.addT (S.cvec x k) (S.mulT t (S.cvec y k))⟩ = sx⁻¹ * vecOf z k
          have h1 : (eF ⟨S.addT (S.cvec x k) (S.mulT t (S.cvec y k))⟩ : K₀) =
              vecOf x k + (sy / sx) * vecOf y k := by
            rw [← fieldOfVerifyTable_add hft, map_add, ← fieldOfVerifyTable_mul hft, map_mul, het]
          rw [h1, ← hk]; field_simp [hsx]
  · obtain ⟨c, hc, hvec⟩ := (hcollin_iff (S.cvec S.p0) _ (let ⟨i, _, hi⟩ := hnz S.p0; ⟨i, hi⟩)).1 hcvec_p0
    have he_eq : (fun k : Fin (2 * S.m) => (eF ⟨if k.1 = 0 then S.oneQ else S.zeroQ⟩ : K₀)) =
        fun k => if k.1 = 0 then 1 else 0 := by
      ext k; split_ifs <;> [rw [← fieldOfVerifyTable_one hft, map_one]; rw [← fieldOfVerifyTable_zero hft, map_zero]]
    rw [he_eq] at hvec
    exact (Projectivization.mk_eq_mk_iff K₀ (vecOf S.p0) _ (hvec_nz S.p0) _).2
      ⟨(Units.mk0 c hc)⁻¹, by
        have := congrArg (c⁻¹ • ·) hvec
        simpa [vecOf, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0,
          smul_smul, inv_mul_cancel₀ hc] using this⟩
  · obtain ⟨c, hc, hvec⟩ := (hcollin_iff (S.cvec S.q0) _ (let ⟨i, _, hi⟩ := hnz S.q0; ⟨i, hi⟩)).1 hcvec_q0
    have he_eq : (fun k : Fin (2 * S.m) => (eF ⟨if k.1 = 1 then S.oneQ else S.zeroQ⟩ : K₀)) =
        fun k => if k.1 = 1 then 1 else 0 := by
      ext k; split_ifs <;> [rw [← fieldOfVerifyTable_one hft, map_one]; rw [← fieldOfVerifyTable_zero hft, map_zero]]
    rw [he_eq] at hvec
    exact (Projectivization.mk_eq_mk_iff K₀ (vecOf S.q0) _ (hvec_nz S.q0) _).2
      ⟨(Units.mk0 c hc)⁻¹, by
        have := congrArg (c⁻¹ • ·) hvec
        simpa [vecOf, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0,
          smul_smul, inv_mul_cancel₀ hc] using this⟩
  · intro v hv
    let w : V₀ := fun k => eF ⟨v k⟩
    have hw : w ≠ 0 := fun h0 => by
      obtain ⟨k, hk⟩ := hv
      apply hk
      have h1 := congrArg eF.symm (congrFun h0 k)
      change eF.symm (eF ⟨v k⟩) = eF.symm (0 : K₀) at h1
      rw [map_zero, RingEquiv.symm_apply_apply] at h1
      exact congrArg FinF.val (h1.trans (fieldOfVerifyTable_zero hft).symm)
    let z₀ := ι.symm (Projectivization.mk K₀ w hw)
    obtain ⟨c₀, hc₀⟩ := (Projectivization.mk_eq_mk_iff K₀ (vecOf z₀) w (hvec_nz z₀) hw).1
      (ι.apply_symm_apply _)
    have hc_true : collinFin S.addT S.mulT S.zeroQ (S.cvec z₀) v = true :=
      (hcollin_iff (S.cvec z₀) v (let ⟨i, _, hi⟩ := hnz z₀; ⟨i, hi⟩)).2
        ⟨(c₀⁻¹ : K₀ˣ), Units.ne_zero _, by
          have := congrArg ((c₀⁻¹ : K₀) • ·) hc₀.symm
          simpa [vecOf, w, Units.smul_def, smul_smul, inv_mul_cancel₀ c₀.ne_zero] using this.symm⟩
    unfold findPointOfVec
    rcases hf : (List.finRange M).find? fun z => collinFin S.addT S.mulT S.zeroQ (S.cvec z) v with _ | z
    · exfalso
      exact absurd hc_true (List.find?_eq_none.1 hf z₀ (List.mem_finRange z₀))
    · simp only [Option.getD_some]
      have hz_true : collinFin S.addT S.mulT S.zeroQ (S.cvec z) v = true :=
        List.find?_some (p := fun z => collinFin S.addT S.mulT S.zeroQ (S.cvec z) v) hf
      obtain ⟨c, hc, hvec⟩ := (hcollin_iff (S.cvec z) v (let ⟨i, _, hi⟩ := hnz z; ⟨i, hi⟩)).1 hz_true
      exact (Projectivization.mk_eq_mk_iff K₀ (vecOf z) w (hvec_nz z) hw).2
        ⟨(Units.mk0 c hc)⁻¹, by
          have := congrArg (c⁻¹ • ·) hvec
          simpa [vecOf, w, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0,
            smul_smul, inv_mul_cancel₀ hc] using this⟩

end GaloisGroups.E2E.Primitive
