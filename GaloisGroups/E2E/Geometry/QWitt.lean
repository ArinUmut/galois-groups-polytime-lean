import GaloisGroups.E2E.Geometry.QAut
import GaloisGroups.E2E.Interface.Literature

/-!
# Witt's theorem on `𝔽₂^d × 𝔽₂^d` (family (Q))

`witt_pair`: under the literature hypothesis `WittQuadraticChar2`, for a form `q` with polarization
`B = stdSympF2 d` and two independent pairs `(u, w)`, `(u', w')` with `q(u) = q(u')`, `q(w) = q(w')`,
`B(u, w) = B(u', w')`, some `g ∈ Sp(V, B)` with `q ∘ g = q` maps `u ↦ u'`, `w ↦ w'`.

`WittQuadraticChar2` is stated on `𝔽₂^a`; the form is transported along a linear isomorphism
`V ≃ 𝔽₂^{d+d}` (`qfOf`, `witt_transport`).
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {d : ℕ}

theorem B_smul_left (a : ZMod 2) (x y : V2 d) : stdSympF2 d (a • x) y = a * stdSympF2 d x y := by
  simp only [stdSympF2, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem B_smul_right (a : ZMod 2) (x y : V2 d) : stdSympF2 d x (a • y) = a * stdSympF2 d x y := by
  rw [B_comm, B_smul_left, B_comm]

/-- `stdSympF2 d` as a bilinear form. -/
def BLin (d : ℕ) : LinearMap.BilinForm (ZMod 2) (V2 d) :=
  LinearMap.mk₂ (ZMod 2) (stdSympF2 d) B_add_left B_smul_left B_add_right B_smul_right

theorem BLin_apply (x y : V2 d) : BLin d x y = stdSympF2 d x y := rfl

theorem qform_zero (q : QFormsOver (stdSympF2 d)) : q.1 0 = 0 := by
  have h := q.2 0 0
  rw [add_zero, B_self, add_zero] at h
  have h2 : q.1 0 + q.1 0 = 0 := CharTwo.add_self_eq_zero _
  rw [← h] at h2
  exact h2

/-- A form polarizing to `B`, as a `QuadraticForm`. -/
def qfOf (q : QFormsOver (stdSympF2 d)) : QuadraticForm (ZMod 2) (V2 d) where
  toFun := q.1
  toFun_smul a x := by
    rcases zmod2_cases a with rfl | rfl
    · rw [zero_smul, qform_zero, zero_mul, zero_smul]
    · rw [one_smul, one_mul, one_smul]
  exists_companion' := ⟨BLin d, fun x y => by rw [q.2]; rfl⟩

theorem qfOf_apply (q : QFormsOver (stdSympF2 d)) (x : V2 d) : qfOf q x = q.1 x := rfl

theorem q_comb (q : QFormsOver (stdSympF2 d)) (s t : ZMod 2) (x y : V2 d) :
    q.1 (s • x + t • y) = s * s * q.1 x + t * t * q.1 y + s * t * stdSympF2 d x y := by
  rw [q.2, B_smul_left, B_smul_right]
  have h1 : q.1 (s • x) = s * s * q.1 x := by
    have := (qfOf q).map_smul s x
    simpa [qfOf_apply, smul_eq_mul] using this
  have h2 : q.1 (t • y) = t * t * q.1 y := by
    have := (qfOf q).map_smul t y
    simpa [qfOf_apply, smul_eq_mul] using this
  rw [h1, h2]; ring

theorem polar_qfOf (q : QFormsOver (stdSympF2 d)) (x y : V2 d) :
    QuadraticMap.polar (qfOf q) x y = stdSympF2 d x y := by
  simp only [QuadraticMap.polar, qfOf_apply, q.2]
  ring

theorem li_pair_iff {u w : V2 d} :
    LinearIndependent (ZMod 2) ![u, w] ↔ u ≠ 0 ∧ w ≠ 0 ∧ u ≠ w := by
  rw [LinearIndependent.pair_iff]
  constructor
  · intro h
    refine ⟨fun hu => ?_, fun hw => ?_, fun huw => ?_⟩
    · have := h 1 0 (by simp [hu]); exact one_ne_zero this.1
    · have := h 0 1 (by simp [hw]); exact one_ne_zero this.2
    · have := h 1 1 (by rw [huw, one_smul, add_self_V2]); exact one_ne_zero this.1
  · rintro ⟨hu, hw, huw⟩ s t hst
    rcases zmod2_cases s with rfl | rfl <;> rcases zmod2_cases t with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · simp at hst; exact absurd hst hw
    · simp at hst; exact absurd hst hu
    · simp only [one_smul] at hst; exact absurd (eq_of_add_eq_zero_V2 hst) huw

/-- A linear isomorphism `V ≃ 𝔽₂^{d+d}`. -/
noncomputable def toFin (d : ℕ) : V2 d ≃ₗ[ZMod 2] (Fin (d + d) → ZMod 2) :=
  LinearEquiv.ofFinrankEq _ _ (by simp)

/-- **Witt's theorem for pairs**, from `WittQuadraticChar2`. -/
theorem witt_pair (hW : WittQuadraticChar2) (q : QFormsOver (stdSympF2 d)) {u w u' w' : V2 d}
    (hu : u ≠ 0) (hw : w ≠ 0) (huw : u ≠ w) (hu' : u' ≠ 0) (hw' : w' ≠ 0) (huw' : u' ≠ w')
    (h1 : q.1 u = q.1 u') (h2 : q.1 w = q.1 w') (h3 : stdSympF2 d u w = stdSympF2 d u' w') :
    ∃ g ∈ sympPerms d, (∀ x, q.1 (g x) = q.1 x) ∧ g u = u' ∧ g w = w' := by
  classical
  set E := toFin d
  set Q' : QuadraticForm (ZMod 2) (Fin (d + d) → ZMod 2) := (qfOf q).comp E.symm.toLinearMap
  have hQ' : ∀ y, Q' y = q.1 (E.symm y) := fun _ => rfl
  have hpol : ∀ x y, QuadraticMap.polar Q' x y = stdSympF2 d (E.symm x) (E.symm y) := by
    intro x y
    rw [← polar_qfOf]
    show Q' (x + y) - Q' x - Q' y =
      qfOf q (E.symm x + E.symm y) - qfOf q (E.symm x) - qfOf q (E.symm y)
    rw [hQ', hQ', hQ', map_add]; rfl
  have hnd : (QuadraticMap.polarBilin Q').Nondegenerate := by
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · apply E.symm.injective
      rw [map_zero]
      apply B_nondeg
      intro z
      have := hx (E z)
      rw [QuadraticMap.polarBilin_apply_apply, hpol, LinearEquiv.symm_apply_apply] at this
      rw [this, B_zero_left]
    · apply E.symm.injective
      rw [map_zero]
      apply B_nondeg
      intro z
      have := hy (E z)
      rw [QuadraticMap.polarBilin_apply_apply, hpol, LinearEquiv.symm_apply_apply, B_comm] at this
      rw [this, B_zero_left]
  have hli : ∀ {a b : V2 d}, a ≠ 0 → b ≠ 0 → a ≠ b →
      LinearIndependent (ZMod 2) ![E a, E b] := fun {a b} ha hb hab => by
    have := (li_pair_iff.2 ⟨ha, hb, hab⟩).map' E.toLinearMap E.ker
    convert this using 1
    funext i; fin_cases i <;> rfl
  have huv := hli hu hw huw
  have huv' := hli hu' hw' huw'
  let f := huv.linearCombinationEquiv.symm ≪≫ₗ huv'.linearCombinationEquiv
  have hval : ∀ x : Submodule.span (ZMod 2) (Set.range ![E u, E w]),
      (x : Fin (d + d) → ZMod 2) = huv.repr x 0 • E u + huv.repr x 1 • E w ∧
        (f x : Fin (d + d) → ZMod 2) = huv.repr x 0 • E u' + huv.repr x 1 • E w' := fun x => by
    constructor
    · conv_lhs => rw [← huv.linearCombination_repr x]
      simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_two]
    · change ((huv'.linearCombinationEquiv (huv.repr x) : _) : Fin (d + d) → ZMod 2) = _
      rw [LinearIndependent.linearCombinationEquiv_apply_coe]
      simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_two]
  obtain ⟨g', hg', hfg⟩ := hW (d + d) Q' hnd _ _ f fun x => by
    rw [(hval x).2, (hval x).1, hQ', hQ', map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, q_comb, q_comb, h1, h2, h3]
  have e : ∀ i, f ⟨![E u, E w] i, Submodule.subset_span ⟨i, rfl⟩⟩ = ![E u', E w'] i := fun i => by
    have e1 : (⟨![E u, E w] i, Submodule.subset_span ⟨i, rfl⟩⟩ :
        Submodule.span (ZMod 2) (Set.range ![E u, E w])) =
        huv.linearCombinationEquiv (Finsupp.single i 1) := Subtype.ext (by simp)
    rw [e1]
    simp [f]
  let L : V2 d ≃ₗ[ZMod 2] V2 d := E.trans (g'.trans E.symm)
  have hL : ∀ x, L x = E.symm (g' (E x)) := fun _ => rfl
  have hq : ∀ x, q.1 (L x) = q.1 x := fun x => by
    rw [hL, ← hQ', hg', hQ', LinearEquiv.symm_apply_apply]
  refine ⟨L.toEquiv, ⟨fun x y => L.map_add x y, fun x y => ?_⟩, hq, ?_, ?_⟩
  · have hB : ∀ a b : V2 d, stdSympF2 d a b = q.1 (a + b) + q.1 a + q.1 b := fun a b => by
      rw [q.2]
      generalize q.1 a = r; generalize q.1 b = s; generalize stdSympF2 d a b = k
      revert r s k; decide
    change stdSympF2 d (L x) (L y) = stdSympF2 d x y
    rw [hB, hB x y, ← map_add, hq, hq, hq]
  · change L u = u'
    have := hfg ⟨![E u, E w] 0, Submodule.subset_span ⟨0, rfl⟩⟩
    rw [e 0] at this
    rw [hL]
    change E.symm (g' (E u)) = u'
    rw [show E u = ![E u, E w] 0 from rfl, this]
    exact LinearEquiv.symm_apply_apply E u'
  · change L w = w'
    have := hfg ⟨![E u, E w] 1, Submodule.subset_span ⟨1, rfl⟩⟩
    rw [e 1] at this
    rw [hL]
    change E.symm (g' (E w)) = w'
    rw [show E w = ![E u, E w] 1 from rfl, this]
    exact LinearEquiv.symm_apply_apply E w'

end GaloisGroups.E2E.Geometry
