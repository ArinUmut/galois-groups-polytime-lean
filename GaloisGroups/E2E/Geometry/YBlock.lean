import Mathlib

/-!
# Family (Y): block-diagonal alternating forms (model)

`Bg g` on `K^m`: `Bg g p q = Σ_{a < m/2} g_a (p_{2a} q_{2a+1} - p_{2a+1} q_{2a})`.
`Bg_basis`: `Bg g (e_s) (e_t)` is `g_{s/2}` for `s` even and `t = s + 1`, `-g_{s/2}` for `s` odd and
`t + 1 = s`, and `0` otherwise. `Bg_alt`, `Bg_nondegenerate` (`m` even, all `g_a ≠ 0`).
-/

namespace GaloisGroups.E2E.Geometry

variable {K : Type*} [Field K] {m : ℕ}

/-- The entry `i` of a vector (`0` outside the range). -/
def pe (p : Fin m → K) (i : ℕ) : K := if h : i < m then p ⟨i, h⟩ else 0

theorem pe_add (p q : Fin m → K) (i : ℕ) : pe (p + q) i = pe p i + pe q i := by
  unfold pe; split_ifs <;> simp

theorem pe_smul (c : K) (p : Fin m → K) (i : ℕ) : pe (c • p) i = c * pe p i := by
  unfold pe; split_ifs <;> simp

theorem pe_single (s : Fin m) (i : ℕ) : pe (Pi.single s (1 : K) : Fin m → K) i = if i = s.1 then 1 else 0 := by
  unfold pe
  by_cases h : i < m
  · rw [dif_pos h]
    by_cases his : i = s.1
    · have : (⟨i, h⟩ : Fin m) = s := Fin.ext his
      rw [this]; simp [his]
    · have : (⟨i, h⟩ : Fin m) ≠ s := fun e => his (congrArg Fin.val e)
      simp [Pi.single_apply, this, his]
  · rw [dif_neg h]
    have : i ≠ s.1 := fun e => h (e ▸ s.2)
    simp [this]
/-- The block form with scalars `g`. -/
def Bg (g : ℕ → K) : LinearMap.BilinForm K (Fin m → K) :=
  LinearMap.mk₂ K (fun p q => ∑ a ∈ Finset.range (m / 2),
      g a * (pe p (2 * a) * pe q (2 * a + 1) - pe p (2 * a + 1) * pe q (2 * a)))
    (fun p p' q => by
      simp only [pe_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring)
    (fun c p q => by
      simp only [pe_smul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring)
    (fun p q q' => by
      simp only [pe_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring)
    (fun c p q => by
      simp only [pe_smul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring)

theorem Bg_apply (g : ℕ → K) (p q : Fin m → K) : Bg g p q = ∑ a ∈ Finset.range (m / 2),
    g a * (pe p (2 * a) * pe q (2 * a + 1) - pe p (2 * a + 1) * pe q (2 * a)) := rfl

theorem Bg_isAlt (g : ℕ → K) : (Bg (m := m) g).IsAlt := by
  intro p
  rw [Bg_apply]
  exact Finset.sum_eq_zero fun a _ => by ring

/-- The entry of the block form on basis vectors. -/
def blockEntry (g : ℕ → K) (s t : ℕ) : K :=
  if s % 2 = 0 ∧ t = s + 1 then g (s / 2) else if s % 2 = 1 ∧ t + 1 = s then - g (s / 2) else 0

theorem Bg_basis (g : ℕ → K) (hm : m % 2 = 0) (s t : Fin m) :
    Bg g (Pi.single s (1 : K)) (Pi.single t (1 : K)) = blockEntry g s.1 t.1 := by
  rw [Bg_apply]
  simp only [pe_single]
  have hs := s.2
  have ht := t.2
  rw [Finset.sum_eq_single (s.1 / 2)]
  · unfold blockEntry
    split_ifs <;> first | (exfalso; omega) | ring
  · intro a _ hne
    have h1 : 2 * a ≠ s.1 := by omega
    have h2 : 2 * a + 1 ≠ s.1 := by omega
    simp [h1, h2]
  · intro hmem
    exfalso
    apply hmem
    rw [Finset.mem_range]
    omega

theorem Bg_right_basis (g : ℕ → K) (hm : m % 2 = 0) (p : Fin m → K) (t : Fin m) :
    Bg g p (Pi.single t (1 : K)) =
      if t.1 % 2 = 0 then - g (t.1 / 2) * pe p (t.1 + 1) else g (t.1 / 2) * pe p (t.1 - 1) := by
  rw [Bg_apply]
  simp only [pe_single]
  have ht := t.2
  rw [Finset.sum_eq_single (t.1 / 2)]
  · by_cases h0 : t.1 % 2 = 0
    · rw [if_pos h0]
      have e1 : 2 * (t.1 / 2) = t.1 := by omega
      have e2 : 2 * (t.1 / 2) + 1 ≠ t.1 := by omega
      simp [e1, e2]
    · rw [if_neg h0]
      have e1 : 2 * (t.1 / 2) + 1 = t.1 := by omega
      have e2 : 2 * (t.1 / 2) ≠ t.1 := by omega
      have e3 : 2 * (t.1 / 2) = t.1 - 1 := by omega
      have e4 : t.1 - 1 + 1 = t.1 := by omega
      have e5 : t.1 - 1 ≠ t.1 := by omega
      simp [e1, e2, e3, e4, e5]
  · intro a _ hne
    have h1 : 2 * a ≠ t.1 := by omega
    have h2 : 2 * a + 1 ≠ t.1 := by omega
    simp [h1, h2]
  · intro hmem
    exfalso
    apply hmem
    rw [Finset.mem_range]
    omega

theorem Bg_nondegenerate (g : ℕ → K) (hm : m % 2 = 0) (hg : ∀ a, a < m / 2 → g a ≠ 0) :
    (Bg (m := m) g).Nondegenerate := by
  have key : ∀ p : Fin m → K, (∀ q, Bg g p q = 0) → p = 0 := by
    intro p hp
    funext i
    have hi := i.2
    by_cases h0 : i.1 % 2 = 0
    · have ht : i.1 + 1 < m := by omega
      have := hp (Pi.single ⟨i.1 + 1, ht⟩ 1)
      rw [Bg_right_basis g hm] at this
      have h1 : ¬ (i.1 + 1) % 2 = 0 := by omega
      rw [if_neg h1] at this
      have e1 : (i.1 + 1) / 2 = i.1 / 2 := by omega
      have e2 : i.1 + 1 - 1 = i.1 := by omega
      simp only [e1, e2, pe, dif_pos hi] at this
      exact (mul_eq_zero.1 this).resolve_left (hg _ (by omega))
    · have h1 : i.1 % 2 = 1 := by omega
      have ht : i.1 - 1 < m := by omega
      have := hp (Pi.single ⟨i.1 - 1, ht⟩ 1)
      rw [Bg_right_basis g hm] at this
      have h2 : (i.1 - 1) % 2 = 0 := by omega
      rw [if_pos h2] at this
      have e1 : (i.1 - 1) / 2 = i.1 / 2 := by omega
      have e2 : i.1 - 1 + 1 = i.1 := by omega
      simp only [e1, e2, pe, dif_pos hi] at this
      have h3 : g (i.1 / 2) * p i = 0 := by simpa using this
      exact (mul_eq_zero.1 h3).resolve_left (hg _ (by omega))
  refine ⟨fun x hx => key x hx, fun y hy => key y fun q => ?_⟩
  have halt := Bg_isAlt (m := m) g
  rw [← LinearMap.BilinForm.IsAlt.neg_eq halt q y, hy q, neg_zero]

/-- The vector `e_0 + e_{2a}`. -/
def pvec (m a : ℕ) : Fin m → K := fun j => if j.1 = 0 ∨ j.1 = 2 * a then 1 else 0

/-- The vector `e_1 + v e_{2a+1}`. -/
def qvec (m a : ℕ) (v : K) : Fin m → K := fun j => if j.1 = 1 then 1 else if j.1 = 2 * a + 1 then v else 0

theorem Bg_pq (g : ℕ → K) {a : ℕ} (ha1 : 1 ≤ a) (ha : a < m / 2) (v : K) :
    Bg g (pvec m a) (qvec m a v) = g 0 + v * g a := by
  rw [Bg_apply]
  have hterm : ∀ a' ∈ Finset.range (m / 2),
      g a' * (pe (pvec m a) (2 * a') * pe (qvec m a v) (2 * a' + 1) -
        pe (pvec m a) (2 * a' + 1) * pe (qvec m a v) (2 * a')) =
      (if a' = 0 then g 0 else 0) + (if a' = a then g a * v else 0) := by
    intro a' ha'
    rw [Finset.mem_range] at ha'
    have h1 : 2 * a' < m := by omega
    have h2 : 2 * a' + 1 < m := by omega
    have h3 : 2 * a < m := by omega
    have h4 : 1 < m := by omega
    simp only [pe, pvec, qvec, dif_pos h1, dif_pos h2]
    split_ifs <;> first | (exfalso; omega) | (subst_vars; ring) | ring | skip
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq', Finset.mem_range, show 0 < m / 2 by omega, ha]
  ring
end GaloisGroups.E2E.Geometry
