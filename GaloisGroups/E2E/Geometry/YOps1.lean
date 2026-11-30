import GaloisGroups.E2E.Geometry.YBlock
import GaloisGroups.E2E.Geometry.QuotientY

/-!
# Family (Y): the model permutations of the generators (step 1)

* `sympPerm B v c`: the symplectic transvection `x ↦ x + c B(v, x) v`, an `IsSSim B · id 1`;
* `dgv s x`: scales the even coordinates `2a` by `s a`; `dgPermS s`: the permutation, with
  `Bg g (dgv s x) (dgv s y) = Bg (g · s) x y`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {K : Type} [Field K] {m : ℕ}

section Transv

variable (B : LinearMap.BilinForm K (Fin m → K)) (hB : B.IsAlt)

include hB

theorem B_vv (v : Fin m → K) : B v v = 0 := hB v

/-- The symplectic transvection. -/
def sympPerm (v : Fin m → K) (c : K) : Perm (Fin m → K) where
  toFun x := x + (c * B v x) • v
  invFun x := x - (c * B v x) • v
  left_inv x := by
    have : B v (x + (c * B v x) • v) = B v x := by
      rw [map_add, map_smul, hB v]; simp
    simp only [this]; abel
  right_inv x := by
    have : B v (x - (c * B v x) • v) = B v x := by
      rw [map_sub, map_smul, hB v]; simp
    simp only [this]; abel

theorem sympPerm_apply (v : Fin m → K) (c : K) (x : Fin m → K) :
    sympPerm B hB v c x = x + (c * B v x) • v := rfl

theorem sympPerm_isSSim (v : Fin m → K) (c : K) :
    IsSSim B (sympPerm B hB v c) (RingEquiv.refl K) 1 := by
  refine ⟨fun x y => ?_, fun a x => ?_, fun x y => ?_⟩
  · simp only [sympPerm_apply, map_add, add_smul, mul_add]
    abel
  · simp only [sympPerm_apply, map_smul, smul_add, smul_smul, RingEquiv.refl_apply, smul_eq_mul]
    congr 1
    rw [mul_left_comm]
  · simp only [sympPerm_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, RingEquiv.refl_apply, one_mul, hB v]
    have h1 : B x v = - B v x := (LinearMap.BilinForm.IsAlt.neg_eq hB v x).symm
    rw [h1]
    ring

theorem sympPerm_mem_Sp (v : Fin m → K) (c : K) : sympPerm B hB v c ∈ Sp K (Fin m → K) B :=
  mem_Sp_of_isSSim (sympPerm_isSSim B hB v c)

theorem sympPerm_mem_transvSet (v : Fin m → K) (c : K) :
    sympPerm B hB v c ∈ {g : Perm (Fin m → K) | ∃ (v : Fin m → K) (c : K), ∀ x, g x = x + (c * B v x) • v} :=
  ⟨v, c, fun x => rfl⟩

end Transv

section Diag

/-- Scales the even coordinates `2a` by `s a`. -/
def dgv (s : ℕ → K) (x : Fin m → K) : Fin m → K :=
  fun j => (if j.1 % 2 = 0 then s (j.1 / 2) else 1) * x j

theorem pe_dgv (s : ℕ → K) (x : Fin m → K) (i : ℕ) :
    pe (dgv s x) i = (if i % 2 = 0 then s (i / 2) else 1) * pe x i := by
  unfold pe dgv
  by_cases h : i < m
  · rw [dif_pos h, dif_pos h]
  · rw [dif_neg h, dif_neg h]; simp

/-- The diagonal permutation. -/
def dgPermS (s : ℕ → K) (hs : ∀ a, s a ≠ 0) : Perm (Fin m → K) where
  toFun := dgv s
  invFun := dgv (fun a => (s a)⁻¹)
  left_inv x := by
    funext j
    unfold dgv
    split_ifs with h
    · rw [← mul_assoc, inv_mul_cancel₀ (hs _), one_mul]
    · simp
  right_inv x := by
    funext j
    unfold dgv
    split_ifs with h
    · rw [← mul_assoc, mul_inv_cancel₀ (hs _), one_mul]
    · simp

theorem Bg_dgv (g s : ℕ → K) (x y : Fin m → K) :
    Bg g (dgv s x) (dgv s y) = Bg (fun a => g a * s a) x y := by
  rw [Bg_apply, Bg_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pe_dgv, pe_dgv, pe_dgv, pe_dgv]
  have e1 : (2 * a) % 2 = 0 := by omega
  have e2 : (2 * a + 1) % 2 = 1 := by omega
  have e3 : 2 * a / 2 = a := by omega
  have e4 : (2 * a + 1) / 2 = a := by omega
  rw [if_pos e1, if_neg (show ¬ (2 * a + 1) % 2 = 0 by omega), e3]
  ring

theorem dgv_add (s : ℕ → K) (x y : Fin m → K) : dgv s (x + y) = dgv s x + dgv s y := by
  funext j; simp [dgv, mul_add]

theorem dgv_smul (s : ℕ → K) (a : K) (x : Fin m → K) : dgv s (a • x) = a • dgv s x := by
  funext j; simp only [dgv, Pi.smul_apply, smul_eq_mul]; ring

/-- Constant scaling of the even coordinates multiplies `Bg g` by the constant. -/
theorem dgPermS_const_isSSim (g : ℕ → K) (c : K) (hc : c ≠ 0) :
    IsSSim (Bg (m := m) g) (dgPermS (fun _ => c) fun _ => hc) (RingEquiv.refl K) c := by
  refine ⟨fun x y => dgv_add (fun _ => c) x y, fun a x => dgv_smul (fun _ => c) a x, fun x y => ?_⟩
  show Bg g (dgv (fun _ => c) x) (dgv (fun _ => c) y) = c * (RingEquiv.refl K) (Bg g x y)
  rw [Bg_dgv]
  simp only [RingEquiv.refl_apply, Bg_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

end Diag

end GaloisGroups.E2E.Geometry
