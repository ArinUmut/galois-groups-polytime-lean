import GaloisGroups.E2E.Geometry.YOps1
import GaloisGroups.E2E.Geometry.PGen1

/-!
# Family (Y): the Frobenius generator (model, step 2)

`frobPerm g p`: `x ↦ dgv (g^p / g) (x^p)`; `IsSSim (Bg g) (frobPerm g p) (frobAut K p) 1`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {K : Type} [Field K] [Finite K] {m : ℕ} (p : ℕ) [Fact p.Prime] [CharP K p]

theorem pe_coordAut (σ : RingAut K) (x : Fin m → K) (i : ℕ) :
    pe (coordAut m σ x) i = σ (pe x i) := by
  unfold pe
  by_cases h : i < m
  · rw [dif_pos h, dif_pos h]; rfl
  · rw [dif_neg h, dif_neg h]; simp

/-- The Frobenius similitude of `Bg g`. -/
noncomputable def frobPerm (g : ℕ → K) (hg : ∀ a, g a ≠ 0) : Perm (Fin m → K) :=
  dgPermS (fun a => (g a) ^ p / g a) (fun a => div_ne_zero (pow_ne_zero _ (hg a)) (hg a)) *
    coordAut m (frobAut K p)

theorem frobPerm_apply (g : ℕ → K) (hg : ∀ a, g a ≠ 0) (x : Fin m → K) :
    frobPerm p g hg x = dgv (fun a => (g a) ^ p / g a) (coordAut m (frobAut K p) x) := rfl

theorem frobPerm_isSSim (g : ℕ → K) (hg : ∀ a, g a ≠ 0) :
    IsSSim (Bg (m := m) g) (frobPerm p g hg) (frobAut K p) 1 := by
  refine ⟨fun x y => ?_, fun a x => ?_, fun x y => ?_⟩
  · rw [frobPerm_apply, frobPerm_apply, frobPerm_apply]
    have : coordAut m (frobAut K p) (x + y) =
        coordAut m (frobAut K p) x + coordAut m (frobAut K p) y := by
      funext j; exact map_add (frobAut K p) _ _
    rw [this, dgv_add]
  · rw [frobPerm_apply, frobPerm_apply]
    have : coordAut m (frobAut K p) (a • x) =
        frobAut K p a • coordAut m (frobAut K p) x := by
      funext j; exact map_mul (frobAut K p) _ _
    rw [this, dgv_smul]
  · rw [frobPerm_apply, frobPerm_apply, Bg_dgv, one_mul]
    rw [Bg_apply, Bg_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [pe_coordAut, map_mul, map_sub]
    have : g a * ((g a) ^ p / g a) = (g a) ^ p := by field_simp [hg a]
    have h1 : frobAut K p (g a) = g a ^ p := by simpa using frobAut_pow_apply p 1 (g a)
    rw [this, h1]

end GaloisGroups.E2E.Geometry
