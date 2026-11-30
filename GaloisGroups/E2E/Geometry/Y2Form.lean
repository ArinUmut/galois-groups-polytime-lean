import GaloisGroups.E2E.Geometry.Y2Comp5

/-!
# Family (Y), q = 2: alternating forms from Gram bits (model)

`bformD Gm u v = Σ_{i<j} Gm i j (u_i v_j + u_j v_i)` and the bilinear form `BD Gm` with this value.
`BD_isAlt`, `BD_basis`, `BD_nondegenerate_of`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {m : ℕ} (Gm : Fin m → Fin m → ZMod 2)

/-- The Gram form. Uncharged local work: `m²` ring operations. -/
def bformD (u v : Fin m → ZMod 2) : ZMod 2 :=
  ∑ i, ∑ j, if i < j then Gm i j * (u i * v j + u j * v i) else 0

theorem zmod2_two : (2 : ZMod 2) = 0 := rfl

/-- The bilinear form. -/
def BD : LinearMap.BilinForm (ZMod 2) (Fin m → ZMod 2) :=
  LinearMap.mk₂ (ZMod 2) (bformD Gm)
    (fun u u' v => by
      simp only [bformD, Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring)
    (fun c u v => by
      simp only [bformD, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring)
    (fun u v v' => by
      simp only [bformD, Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring)
    (fun c u v => by
      simp only [bformD, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring)

theorem BD_apply (u v : Fin m → ZMod 2) : BD Gm u v = bformD Gm u v := rfl

theorem BD_isAlt : (BD Gm).IsAlt := by
  intro u
  rw [BD_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs
  · have : u i * u j + u j * u i = 2 * (u i * u j) := by ring
    rw [this, zmod2_two, zero_mul, mul_zero]
  · rfl

theorem BD_basis_lt {i j : Fin m} (h : i < j) :
    BD Gm (Pi.single i 1) (Pi.single j 1) = Gm i j := by
  have hji : ¬ j < i := not_lt.2 h.le
  rw [BD_apply]
  unfold bformD
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [h, Pi.single_apply, h.ne]
    · intro b _ hb
      by_cases hlt : i < b
      · simp [hlt, Pi.single_apply, hb, Ne.symm hlt.ne, hlt.ne]
      · simp [hlt]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hab : a < b
    · simp only [hab, if_true]
      by_cases hbi : b = i
      · by_cases haj : a = j
        · subst hbi; subst haj; exact absurd hab hji
        · simp [Pi.single_apply, ha, haj]
      · simp [Pi.single_apply, ha, hbi]
    · simp [hab]
  · intro hh; exact absurd (Finset.mem_univ _) hh

theorem BD_basis (i j : Fin m) :
    BD Gm (Pi.single i 1) (Pi.single j 1) = if i < j then Gm i j else if j < i then Gm j i else 0 := by
  rcases lt_trichotomy i j with h | h | h
  · rw [if_pos h, BD_basis_lt Gm h]
  · subst h
    rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _)]
    exact BD_isAlt Gm _
  · rw [if_neg (not_lt.2 h.le), if_pos h]
    have := LinearMap.BilinForm.IsAlt.neg_eq (BD_isAlt Gm) (Pi.single j 1) (Pi.single i 1)
    rw [BD_basis_lt Gm h] at this
    have h2 : ∀ a : ZMod 2, -a = a := fun a => by fin_cases a <;> rfl
    rw [h2] at this
    exact this.symm

theorem BD_nondegenerate_of (h : ∀ u : Fin m → ZMod 2, u ≠ 0 → ∃ v, BD Gm u v ≠ 0) :
    (BD Gm).Nondegenerate := by
  have key : ∀ u : Fin m → ZMod 2, (∀ v, BD Gm u v = 0) → u = 0 := by
    intro u hu
    by_contra hne
    obtain ⟨v, hv⟩ := h u hne
    exact hv (hu v)
  refine ⟨fun x hx => key x hx, fun y hy => key y fun q => ?_⟩
  have halt := BD_isAlt Gm
  rw [← LinearMap.BilinForm.IsAlt.neg_eq halt q y, hy q, neg_zero]

end GaloisGroups.E2E.Geometry