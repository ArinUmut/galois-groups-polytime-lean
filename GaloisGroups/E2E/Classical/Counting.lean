import Mathlib

/-!
# Counting for family (Y) of Lemma 4.6 (WP-5; inventory D.12)

`V` of dimension `n` over `𝔽_q`, `B` a nondegenerate bilinear form, `u ≠ 0`.

* `card_fiber_functional`: a nonzero functional takes each value on `q^{n-1}` vectors.
* `card_fiber_B`: `#{z : B(u, z - x) = c} = q^{n-1}` (the count in the proof of Lemma 4.6 (Y)).
* `pow_add_le_pow`: `q^a + q ≤ q^{2a-1}` for `q ≥ 2`, `a ≥ 2`; so `s_O ≥ q^{2a-1} - q ≥ q^a = √n`.
-/

namespace GaloisGroups.E2E

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A nonzero functional takes every value on `q^{n-1}` vectors. -/
theorem card_fiber_functional {f : V →ₗ[K] K} (hf : f ≠ 0) (c : K) :
    Nat.card {y : V // f y = c} = Fintype.card K ^ (Module.finrank K V - 1) := by
  obtain ⟨w, hw⟩ : ∃ w, f w ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (LinearMap.ext h)
  have hpre : ∀ c' : K, f ((c' / f w) • w) = c' := fun c' => by
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]
  set y0 := (c / f w) • w
  have hy0 : f y0 = c := hpre c
  let e : {y : V // f y = c} ≃ LinearMap.ker f :=
    { toFun := fun y => ⟨y.1 - y0, by rw [LinearMap.mem_ker, map_sub, y.2, hy0, sub_self]⟩
      invFun := fun z => ⟨z.1 + y0, by rw [map_add, LinearMap.mem_ker.1 z.2, hy0, zero_add]⟩
      left_inv := fun y => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun z => Subtype.ext (add_sub_cancel_right _ _) }
  have hrange : LinearMap.range f = ⊤ :=
    LinearMap.range_eq_top.2 fun c' => ⟨_, hpre c'⟩
  have hrank := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, Module.finrank_self] at hrank
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card]
  congr 1
  omega

/-- **`#{z : B(u, z - x) = c} = q^{n-1}`** for nondegenerate `B` and `u ≠ 0`. -/
theorem card_fiber_B (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate) {u : V} (hu : u ≠ 0)
    (x : V) (c : K) :
    Nat.card {z : V // B u (z - x) = c} = Fintype.card K ^ (Module.finrank K V - 1) := by
  have hf : B u ≠ 0 := fun h => hu (by
    have hmem : u ∈ LinearMap.ker B := h
    rwa [hB.ker_eq_bot, Submodule.mem_bot] at hmem)
  rw [← card_fiber_functional hf c]
  exact Nat.card_congr
    { toFun := fun z => ⟨z.1 - x, z.2⟩
      invFun := fun y => ⟨y.1 + x, by rw [add_sub_cancel_right]; exact y.2⟩
      left_inv := fun z => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun y => Subtype.ext (add_sub_cancel_right _ _) }

/-- `q^a + q ≤ q^{2a-1}` for `q ≥ 2` and `a ≥ 2`. -/
theorem pow_add_le_pow (q a : ℕ) (hq : 2 ≤ q) (ha : 2 ≤ a) : q ^ a + q ≤ q ^ (2 * a - 1) := by
  have h1 : q ≤ q ^ a := by
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ a := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : q ^ (2 * a - 1) = q ^ (a - 1) * q ^ a := by
    rw [← pow_add]; congr 1; omega
  have h3 : 2 ≤ q ^ (a - 1) := by
    calc 2 ≤ q := hq
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ (a - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [h2]
  nlinarith

end GaloisGroups.E2E
