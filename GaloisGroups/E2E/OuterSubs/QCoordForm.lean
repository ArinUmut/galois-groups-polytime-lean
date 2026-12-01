import GaloisGroups.E2E.OuterSubs.QCoordAux

/-!
# Family (Q): the quadratic form of a point set, and the defect correction

Two algebraic steps of the `(Q)` coordinatization:

* `qPoint_levelSet`: the function `1 + 1_{M '' (R - R o)}` on the coordinates is the translated
  quadratic form `Q₀ (M⁻¹ v + R o) + c` when `R` is a bijection onto the level set `{Q₀ = c}`.
* `polar_qPoint`: consequently its polarization is the standard form pulled back by `M`.
* `defect_fix`: if `T` is a symplectic map and `qc (T x) = qr x + B (u₀, x)` with `qr u₀ = 0`, then
  `x ↦ T (x + B (x, u₀) u₀)` is an isometry from `qr` to `qc`.

These are independent of how the coordinates were computed.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open QCoord (QV polarF z2_self z2_add_cancel)

namespace QForm

variable {m d n : ℕ} {c : ZMod 2}

theorem z2_polar_key (A B E F G K cc : ZMod 2) (hK : K = cc) :
    (A + B + E + F + G + K + cc) + (A + F + K + cc) + (B + G + K + cc) = E := by
  revert A B E F G K cc hK
  decide

theorem z2_expand (s p q g : ZMod 2) (h : s + p + q = g) : s = p + q + g := by
  revert s p q g h
  decide

theorem z2_mul_self (a : ZMod 2) : a * a = a := by
  revert a; decide

theorem z2_rearr (p r k : ZMod 2) (h : p + r = k) : p + k = r := by
  revert p r k h
  decide

theorem bform_comm {m : ℕ} (B : LinearMap.BilinForm (ZMod 2) (QV m)) (hB : B.IsAlt)
    (x y : QV m) : B x y = B y x := by
  have h := hB (x + y)
  have h1 : B (x + y) (x + y) = B (x + y) x + B (x + y) y := map_add (B (x + y)) x y
  have h2 : B (x + y) x = B x x + B y x := by
    rw [show B (x + y) = B x + B y from map_add B x y, LinearMap.add_apply]
  have h3 : B (x + y) y = B x y + B y y := by
    rw [show B (x + y) = B x + B y from map_add B x y, LinearMap.add_apply]
  rw [h1, h2, h3, hB x, hB y] at h
  simp only [zero_add, add_zero] at h
  exact (z2_add_cancel _ _ h).symm

/-- **The quadratic function of the coordinate point set.**  If `R` is a bijection onto the level
set `{Q₀ = c}` and `cc x = M (R x - R o)`, then the function that is `0` on the coordinate point
set and `1` elsewhere is `Q₀ (M⁻¹ v + R o) + c`. -/
theorem qPoint_levelSet {R : Fin n → V2 d} {o : Fin n} {M : V2 d ≃ₗ[ZMod 2] (QV m)}
    {cc : Fin n → QV m} (hcc : ∀ x, cc x = M (R x - R o))
    (hlev : ∀ u : V2 d, (∃ x, R x = u + R o) ↔ Q0 d (u + R o) = c)
    (u : V2 d) :
    (if (∃ x, cc x = M u) then (0 : ZMod 2) else 1) = Q0 d (u + R o) + c := by
  have hex : (∃ x, cc x = M u) ↔ Q0 d (u + R o) = c := by
    constructor
    · rintro ⟨x, hx⟩
      rw [hcc x] at hx
      have h1 : R x - R o = u := M.injective hx
      have h2 : R x = u + R o := by rw [← h1]; abel
      exact (hlev u).1 ⟨x, h2⟩
    · intro h
      obtain ⟨x, hx⟩ := (hlev u).2 h
      exact ⟨x, by rw [hcc x, show R x - R o = u from by rw [hx]; abel]⟩
  by_cases h : Q0 d (u + R o) = c
  · rw [if_pos (hex.2 h), h]
    exact (z2_self c).symm
  · rw [if_neg (fun hh => h (hex.1 hh))]
    rcases zmod2_cases (Q0 d (u + R o)) with h0 | h1
    · have hc : c = 1 := by
        rcases zmod2_cases c with hc | hc
        · exact absurd (by rw [h0, hc]) h
        · exact hc
      rw [h0, hc]; simp
    · have hc : c = 0 := by
        rcases zmod2_cases c with hc | hc
        · exact hc
        · exact absurd (by rw [h1, hc]) h
      rw [h1, hc]; simp

/-- **The polarization of the coordinate point set is the standard form.** -/
theorem polar_qPoint {R : Fin n → V2 d} {o : Fin n} {M : V2 d ≃ₗ[ZMod 2] (QV m)}
    {cc : Fin n → QV m} (hcc : ∀ x, cc x = M (R x - R o))
    (hlev : ∀ u : V2 d, (∃ x, R x = u + R o) ↔ Q0 d (u + R o) = c)
    (hRo : Q0 d (R o) = c)
    (u v : V2 d) :
    (if (∃ x, cc x = M (u + v)) then (0 : ZMod 2) else 1) +
        (if (∃ x, cc x = M u) then 0 else 1) +
        (if (∃ x, cc x = M v) then 0 else 1) = stdSympF2 d u v := by
  have h1 := qPoint_levelSet (m := m) (c := c) hcc hlev (u + v)
  have h2 := qPoint_levelSet (m := m) (c := c) hcc hlev u
  have h3 := qPoint_levelSet (m := m) (c := c) hcc hlev v
  rw [h1, h2, h3]
  have e1 : Q0 d ((u + v) + R o) = Q0 d u + Q0 d v + stdSympF2 d u v + stdSympF2 d u (R o) +
      stdSympF2 d v (R o) + Q0 d (R o) := by
    rw [Q0_polar (u + v) (R o), Q0_polar u v, B_add_left]
    generalize Q0 d u = a
    generalize Q0 d v = b
    generalize Q0 d (R o) = k
    generalize stdSympF2 d u v = e
    generalize stdSympF2 d u (R o) = f
    generalize stdSympF2 d v (R o) = g
    revert a b k e f g
    decide
  have e2 : Q0 d (u + R o) = Q0 d u + stdSympF2 d u (R o) + Q0 d (R o) := by
    rw [Q0_polar]
    generalize Q0 d u = a
    generalize Q0 d (R o) = k
    generalize stdSympF2 d u (R o) = f
    revert a k f
    decide
  have e3 : Q0 d (v + R o) = Q0 d v + stdSympF2 d v (R o) + Q0 d (R o) := by
    rw [Q0_polar]
    generalize Q0 d v = b
    generalize Q0 d (R o) = k
    generalize stdSympF2 d v (R o) = g
    revert b k g
    decide
  rw [e1, e2, e3]
  exact z2_polar_key _ _ _ _ _ _ _ hRo

end QForm

/-! ### The defect correction -/

/-- **The quadratic defect of a symplectic map is corrected by a transvection.**  If `T` is
additive and preserves the alternating form `B`, and `qc (T x) + qr x = B (u₀, x)` with
`qr u₀ = 0`, then `x ↦ T (x + B (x, u₀) u₀)` carries `qr` to `qc`. -/
theorem defect_fix {m : ℕ} (B : LinearMap.BilinForm (ZMod 2) (QV m)) (hBa : B.IsAlt)
    {qc qr : QV m → ZMod 2}
    (hqc : ∀ u v, polarF qc u v = B u v)
    {T : QV m → QV m} (hTadd : ∀ u v, T (u + v) = T u + T v)
    (hTsmul : ∀ (a : ZMod 2) (u : QV m), T (a • u) = a • T u)
    (hTsymp : ∀ u v, B (T u) (T v) = B u v)
    {u₀ : QV m} (hdef : ∀ x, qc (T x) + qr x = B u₀ x) (hqr_u : qr u₀ = 0) :
    ∀ x, qc (T (x + B x u₀ • u₀)) = qr x := by
  intro x
  set c0 : ZMod 2 := B x u₀ with hc0
  have hTu : qc (T u₀) = 0 := by
    have h1 := hdef u₀
    rw [hqr_u, hBa u₀] at h1
    simpa using h1
  have hexp : ∀ (y z : QV m) (a : ZMod 2),
      qc (y + a • z) = qc y + a * qc z + a * B y z := by
    intro y z a
    rcases zmod2_cases a with rfl | rfl
    · rw [zero_smul, add_zero, zero_mul, zero_mul, add_zero]
      simp
    · rw [one_smul, one_mul, one_mul]
      have h := hqc y z
      unfold polarF at h
      exact QForm.z2_expand _ _ _ _ h
  rw [hTadd, hTsmul, hexp (T x) (T u₀) c0, hTu, hTsymp, hc0, mul_zero, add_zero]
  rw [QForm.z2_mul_self, QForm.bform_comm B hBa]
  have h1 := hdef x
  exact QForm.z2_rearr _ _ _ h1

end GaloisGroups.E2E.OuterSubs
