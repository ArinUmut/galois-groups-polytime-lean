import GaloisGroups.E2E.Towers.ShaGeneral

/-!
# Theorem 6.4 (2): `Ш_cyc(Q_8) = H²(Q_8, 𝔽₂)`

Every 2-cocycle `f : Q_8 × Q_8 → 𝔽₂` is a coboundary on every cyclic subgroup. The proof works in
the central extension `1 → 𝔽₂ → E_f → G → 1` defined by `f` (`twGroup`).

* `isCoboundaryOnT_zpowers_of_sum`: for a normalized cocycle (`f (1, 1) = 0`) and `g` of order
  `n`, if `∑_{k < n} f (g ^ k, g) = 0` then `f` is a coboundary on `⟨g⟩`. In `E_f` the sum is the
  `𝔽₂`-coordinate of `(0, g) ^ n` (`twPow`), so the condition says that the lift `(0, g)` has order
  dividing `n`.
* `pow_four_eq_one_of_conj`: in any group, if `Y X Y⁻¹ = c₁ X⁻¹` and `Y² = c₂ X²` with central
  `c₁, c₂` and `c₁² = 1`, then `X ^ 4 = 1`. For `g` of order `4` in `Q_8` there is `h` with
  `h g h⁻¹ = g⁻¹` and `h² = g²`; applied to the lifts in `E_f`, this gives `(0, g) ^ 4 = 1`.
  The element `-1 = i²` of order `2` is handled by `(0, -1) = c (0, i)²`.
* `sha_Q8`: `ShaCycTop (QuaternionGroup 2)`.

The paper's proof uses that `H²(Q_8, 𝔽₂)` is spanned by products of classes of degree `1`; the
argument here uses the extension group and the relations of `Q_8` instead.
-/

namespace GaloisGroups

section Cyclic

variable {G : Type*} [Group G]

theorem IsCocycleT.apply_one_left {f : G × G → ZMod 2} (hf : IsCocycleT f) (w : G) :
    f (1, w) = f (1, 1) := by
  have h := hf 1 1 w
  rw [one_mul, one_mul] at h
  exact (add_left_cancel h).symm

theorem IsCocycleT.apply_one_right {f : G × G → ZMod 2} (hf : IsCocycleT f) (u : G) :
    f (u, 1) = f (1, 1) := by
  have h := hf u 1 1
  rw [mul_one, mul_one] at h
  exact add_right_cancel h

/-- The partial sums `s m = ∑_{k < m} f (g ^ k, g)`. -/
def cycSum (f : G × G → ZMod 2) (g : G) (m : ℕ) : ZMod 2 :=
  ∑ k ∈ Finset.range m, f (g ^ k, g)

theorem cycSum_zero (f : G × G → ZMod 2) (g : G) : cycSum f g 0 = 0 := by simp [cycSum]

theorem cycSum_succ (f : G × G → ZMod 2) (g : G) (m : ℕ) :
    cycSum f g (m + 1) = cycSum f g m + f (g ^ m, g) := Finset.sum_range_succ _ _

theorem cycSum_formula {f : G × G → ZMod 2} (hf : IsCocycleT f) (h0 : f (1, 1) = 0) (g : G)
    (a b : ℕ) : f (g ^ a, g ^ b) = cycSum f g a + cycSum f g b + cycSum f g (a + b) := by
  have two : (2 : ZMod 2) = 0 := rfl
  induction b with
  | zero =>
    rw [pow_zero, hf.apply_one_right, h0, cycSum_zero, add_zero, add_zero,
      CharTwo.add_self_eq_zero]
  | succ b ih =>
    have h := hf (g ^ a) (g ^ b) g
    rw [← pow_add, ← pow_succ] at h
    rw [show a + (b + 1) = (a + b) + 1 by omega, cycSum_succ, cycSum_succ]
    linear_combination (-1 : ZMod 2) * h + ih - f (g ^ b, g) * two

/-- **A cyclic coboundary criterion.** For a normalized cocycle `f` and `g` of order `n > 0`,
`∑_{k < n} f (g ^ k, g) = 0` implies that `f` is a coboundary on `⟨g⟩`. -/
theorem isCoboundaryOnT_zpowers_of_sum {f : G × G → ZMod 2} (hf : IsCocycleT f)
    (h0 : f (1, 1) = 0) (g : G) (hpos : 0 < orderOf g)
    (hsum : cycSum f g (orderOf g) = 0) : IsCoboundaryOnT (Subgroup.zpowers g) f := by
  classical
  set n := orderOf g with hn
  have hgn : g ^ n = 1 := pow_orderOf_eq_one g
  -- periodicity
  have hper : ∀ m, cycSum f g (n + m) = cycSum f g m := by
    intro m
    simp only [cycSum]
    rw [Finset.sum_range_add]
    have : ∀ k, f (g ^ (n + k), g) = f (g ^ k, g) := fun k => by rw [pow_add, hgn, one_mul]
    simp only [this]
    rw [show (∑ k ∈ Finset.range n, f (g ^ k, g)) = 0 from hsum, zero_add]
  have hmod : ∀ m, cycSum f g m = cycSum f g (m % n) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < n
      · rw [Nat.mod_eq_of_lt hm]
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hm)
        rw [hper, ih m' (by omega), Nat.add_mod_left]
  -- every element of `⟨g⟩` is a natural power
  have hnat : ∀ u ∈ Subgroup.zpowers g, ∃ m : ℕ, g ^ m = u := by
    intro u hu
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    refine ⟨(k % (n : ℤ)).toNat, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), hn, zpow_mod_orderOf]
  let idx : G → ℕ := fun u => if h : ∃ m : ℕ, g ^ m = u then Classical.choose h else 0
  have hidx : ∀ u ∈ Subgroup.zpowers g, g ^ idx u = u := by
    intro u hu
    simp only [idx, dite_eq_left (hnat u hu)]
    exact Classical.choose_spec (hnat u hu)
  have hval : ∀ a b : ℕ, g ^ a = g ^ b → cycSum f g a = cycSum f g b := by
    intro a b hab
    rw [hmod a, hmod b, (pow_eq_pow_iff_modEq.mp hab)]
  refine ⟨fun u => cycSum f g (idx u), fun u hu v hv => ?_⟩
  have hu' := hidx u hu
  have hv' := hidx v hv
  have huv := hidx (u * v) (Subgroup.mul_mem _ hu hv)
  have key := cycSum_formula hf h0 g (idx u) (idx v)
  rw [hu', hv'] at key
  rw [key]
  beta_reduce
  rw [hval (idx (u * v)) (idx u + idx v) (by rw [huv, pow_add, hu', hv'])]
  have two : (2 : ZMod 2) = 0 := rfl
  linear_combination (cycSum f g (idx u + idx v)) * two

end Cyclic

/-! ### The extension group of a normalized cocycle -/

/-- Pairs `(t, g)`; with a normalized cocycle `f` they form the central extension `E_f`. -/
@[ext]
structure TwPair (G : Type*) where
  /-- the `𝔽₂` coordinate -/
  t : ZMod 2
  /-- the `G` coordinate -/
  g : G

section TwGroup

variable {G : Type*} [Group G]

/-- The group law `(s, g) (t, h) = (s + t + f (g, h), g h)` for a normalized cocycle `f`. -/
@[instance_reducible]
def twGroup (f : G × G → ZMod 2) (hf : IsCocycleT f) (h0 : f (1, 1) = 0) : Group (TwPair G) :=
  letI : Mul (TwPair G) := ⟨fun p q => ⟨p.t + q.t + f (p.g, q.g), p.g * q.g⟩⟩
  letI : One (TwPair G) := ⟨⟨0, 1⟩⟩
  letI : Inv (TwPair G) := ⟨fun p => ⟨p.t + f (p.g⁻¹, p.g), p.g⁻¹⟩⟩
  Group.ofLeftAxioms
    (fun p q r => by
      ext
      · show p.t + q.t + f (p.g, q.g) + r.t + f (p.g * q.g, r.g) =
          p.t + (q.t + r.t + f (q.g, r.g)) + f (p.g, q.g * r.g)
        linear_combination hf p.g q.g r.g
      · exact mul_assoc _ _ _)
    (fun p => by
      ext
      · show 0 + p.t + f (1, p.g) = p.t
        rw [hf.apply_one_left, h0, zero_add, add_zero]
      · exact one_mul _)
    (fun p => by
      ext
      · show p.t + f (p.g⁻¹, p.g) + p.t + f (p.g⁻¹, p.g) = 0
        have two : (2 : ZMod 2) = 0 := rfl
        linear_combination (p.t + f (p.g⁻¹, p.g)) * two
      · exact inv_mul_cancel _)

variable (f : G × G → ZMod 2) (hf : IsCocycleT f) (h0 : f (1, 1) = 0)

theorem twMul_def (p q : TwPair G) :
    (letI := twGroup f hf h0; p * q) = ⟨p.t + q.t + f (p.g, q.g), p.g * q.g⟩ := rfl

theorem twOne_def : (letI := twGroup f hf h0; (1 : TwPair G)) = ⟨0, 1⟩ := rfl

/-- `(0, g) ^ m = (∑_{k < m} f (g ^ k, g), g ^ m)`. -/
theorem twPow (g : G) (m : ℕ) :
    (letI := twGroup f hf h0; (⟨0, g⟩ : TwPair G) ^ m) = ⟨cycSum f g m, g ^ m⟩ := by
  let _ := twGroup f hf h0
  induction m with
  | zero =>
    rw [pow_zero, twOne_def, pow_zero, cycSum_zero]
  | succ m ih =>
    rw [pow_succ, ih, twMul_def]
    ext
    · simp only [cycSum, Finset.sum_range_succ, add_zero]
    · exact (pow_succ g m).symm

/-- The elements `(t, 1)` are central and square to `1`. -/
theorem tw_central (s : ZMod 2) (p : TwPair G) :
    (letI := twGroup f hf h0; (⟨s, 1⟩ : TwPair G) * p = p * ⟨s, 1⟩) := by
  rw [twMul_def, twMul_def]
  ext
  · show s + p.t + f (1, p.g) = p.t + s + f (p.g, 1)
    rw [hf.apply_one_left p.g, hf.apply_one_right p.g]
    ring
  · show 1 * p.g = p.g * 1
    rw [one_mul, mul_one]

theorem tw_central_sq (s : ZMod 2) :
    (letI := twGroup f hf h0; (⟨s, 1⟩ : TwPair G) * ⟨s, 1⟩ = 1) := by
  rw [twMul_def, twOne_def]
  ext
  · show s + s + f (1, 1) = 0
    rw [h0]
    have two : (2 : ZMod 2) = 0 := rfl
    linear_combination s * two
  · exact one_mul 1

/-- Two elements with the same `G` coordinate differ by a central element. -/
theorem tw_eq_central_mul (p q : TwPair G) (hpq : p.g = q.g) :
    (letI := twGroup f hf h0; p = (⟨p.t + q.t, 1⟩ : TwPair G) * q) := by
  rw [twMul_def]
  ext
  · show p.t = p.t + q.t + q.t + f (1, q.g)
    rw [hf.apply_one_left, h0]
    have two : (2 : ZMod 2) = 0 := rfl
    linear_combination -(q.t) * two
  · show p.g = 1 * q.g
    rw [one_mul, hpq]

theorem tw_g_mul (p q : TwPair G) : (letI := twGroup f hf h0; (p * q).g) = p.g * q.g := rfl

theorem tw_g_inv (p : TwPair G) : (letI := twGroup f hf h0; p⁻¹.g) = p.g⁻¹ := rfl

end TwGroup

/-- In a group, if `Y X Y⁻¹ = c₁ X⁻¹` and `Y² = c₂ X²` with `c₁`, `c₂` central and `c₁² = 1`, then
`X ^ 4 = 1`. -/
theorem pow_four_eq_one_of_conj {E : Type*} [Group E] {X Y c₁ c₂ : E}
    (hc₁ : ∀ z, c₁ * z = z * c₁) (hc₂ : ∀ z, c₂ * z = z * c₂) (hc₁sq : c₁ * c₁ = 1)
    (hconj : Y * X * Y⁻¹ = c₁ * X⁻¹) (hsq : Y * Y = c₂ * (X * X)) : X ^ 4 = 1 := by
  have e1 : Y * (X * X) * Y⁻¹ = X⁻¹ * X⁻¹ :=
    calc Y * (X * X) * Y⁻¹ = (Y * X * Y⁻¹) * (Y * X * Y⁻¹) := by group
      _ = (c₁ * X⁻¹) * (c₁ * X⁻¹) := by rw [hconj]
      _ = c₁ * (X⁻¹ * c₁) * X⁻¹ := by group
      _ = c₁ * (c₁ * X⁻¹) * X⁻¹ := by rw [← hc₁ X⁻¹]
      _ = (c₁ * c₁) * X⁻¹ * X⁻¹ := by group
      _ = X⁻¹ * X⁻¹ := by rw [hc₁sq, one_mul]
  have hXX : X * X = c₂⁻¹ * (Y * Y) := by rw [hsq]; group
  have hc₂' : ∀ z, c₂⁻¹ * z = z * c₂⁻¹ := fun z => (show Commute c₂ z from hc₂ z).inv_left
  have e2 : Y * (X * X) * Y⁻¹ = X * X := by
    rw [hXX]
    calc Y * (c₂⁻¹ * (Y * Y)) * Y⁻¹ = (Y * c₂⁻¹) * (Y * Y) * Y⁻¹ := by group
      _ = (c₂⁻¹ * Y) * (Y * Y) * Y⁻¹ := by rw [← hc₂' Y]
      _ = c₂⁻¹ * (Y * Y) := by group
  have h22 : X * X = X⁻¹ * X⁻¹ := e2.symm.trans e1
  calc X ^ 4 = (X * X) * (X * X) := by rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two]
    _ = (X⁻¹ * X⁻¹) * (X * X) := by rw [← h22]
    _ = 1 := by group

/-! ### `Q_8` -/

open QuaternionGroup

/-- The partner `h` of an element `g` of order `4` in `Q_8`: `h g h⁻¹ = g⁻¹` and `h² = g²`. -/
def q8Partner : QuaternionGroup 2 → QuaternionGroup 2
  | a _ => xa 0
  | xa _ => a 1

/-- The elements of `Q_8`: `1`, `-1 = a 2`, and elements of order `4` with their partners. -/
theorem q8_cases : ∀ g : QuaternionGroup 2, g = 1 ∨ g = a 2 ∨
    (g ^ 4 = 1 ∧ g ^ 2 ≠ 1 ∧ q8Partner g * g * (q8Partner g)⁻¹ = g⁻¹ ∧
      q8Partner g * q8Partner g = g * g) := by
  decide

theorem q8_minus_one : (a 2 : QuaternionGroup 2) = a 1 * a 1 ∧ (a 2 : QuaternionGroup 2) ^ 2 = 1 ∧
    (a 2 : QuaternionGroup 2) ≠ 1 ∧ (a 1 : QuaternionGroup 2) ^ 4 = 1 ∧
    (a 1 : QuaternionGroup 2) ^ 2 ≠ 1 := by
  decide

section Q8

variable (f : QuaternionGroup 2 × QuaternionGroup 2 → ZMod 2) (hf : IsCocycleT f) (h0 : f (1, 1) = 0)

include hf h0 in
/-- For `g` of order `4` in `Q_8`, `∑_{k < 4} f (g ^ k, g) = 0`. -/
theorem q8_cycSum_four (g : QuaternionGroup 2)
    (hconj : q8Partner g * g * (q8Partner g)⁻¹ = g⁻¹)
    (hsq : q8Partner g * q8Partner g = g * g) : cycSum f g 4 = 0 := by
  let _ := twGroup f hf h0
  set X : TwPair (QuaternionGroup 2) := ⟨0, g⟩
  set Y : TwPair (QuaternionGroup 2) := ⟨0, q8Partner g⟩
  have h1 := tw_eq_central_mul f hf h0 (Y * X * Y⁻¹) X⁻¹ (by
    rw [tw_g_mul, tw_g_mul, tw_g_inv, tw_g_inv]; exact hconj)
  have h2 := tw_eq_central_mul f hf h0 (Y * Y) (X * X) (by
    rw [tw_g_mul, tw_g_mul]; exact hsq)
  have h4 := pow_four_eq_one_of_conj (tw_central f hf h0 _) (tw_central f hf h0 _)
    (tw_central_sq f hf h0 _) h1 h2
  rw [twPow f hf h0 g 4, twOne_def] at h4
  exact congrArg TwPair.t h4

include hf h0 in
/-- Every normalized cocycle of `Q_8` is a coboundary on every cyclic subgroup. -/
theorem q8_isCoboundaryOnT_of_normalized (g : QuaternionGroup 2) :
    IsCoboundaryOnT (Subgroup.zpowers g) f := by
  rcases q8_cases g with rfl | rfl | ⟨h4, h2, hconj, hsq⟩
  · refine isCoboundaryOnT_zpowers_of_sum hf h0 1 (by rw [orderOf_one]; norm_num) ?_
    rw [orderOf_one]
    simp [cycSum, h0]
  · obtain ⟨hm, hm2, hm1, hi4, hi2⟩ := q8_minus_one
    have hord : orderOf (a 2 : QuaternionGroup 2) = 2 := orderOf_eq_prime hm2 hm1
    refine isCoboundaryOnT_zpowers_of_sum hf h0 _ (by rw [hord]; norm_num) ?_
    rw [hord]
    -- `(0, -1) = c (0, i)²`, so `(0, -1)² = (0, i)⁴ = 1`
    have hi : cycSum f (a 1) 4 = 0 := q8_cycSum_four f hf h0 (a 1) (by decide) (by decide)
    let _ := twGroup f hf h0
    have hc := tw_eq_central_mul f hf h0 ⟨0, a 2⟩ ((⟨0, a 1⟩ : TwPair (QuaternionGroup 2)) ^ 2)
      (by rw [twPow f hf h0, hm, pow_two])
    have hY4 : (⟨0, a 1⟩ : TwPair (QuaternionGroup 2)) ^ 4 = 1 := by
      rw [twPow f hf h0, hi, hi4, twOne_def]
    have hsq2 : ((⟨0, a 2⟩ : TwPair (QuaternionGroup 2))) ^ 2 = 1 := by
      rw [hc, Commute.mul_pow (tw_central f hf h0 _ _) 2,
        pow_two (⟨_, 1⟩ : TwPair (QuaternionGroup 2)), tw_central_sq f hf h0, one_mul, ← pow_mul]
      exact hY4
    rw [twPow f hf h0, twOne_def] at hsq2
    exact congrArg TwPair.t hsq2
  · have hord : orderOf g = 2 ^ (1 + 1) := orderOf_eq_prime_pow (p := 2) (n := 1) h2 h4
    refine isCoboundaryOnT_zpowers_of_sum hf h0 g (by rw [hord]; norm_num) ?_
    rw [hord]
    exact q8_cycSum_four f hf h0 g hconj hsq

end Q8

/-- **Theorem 6.4 (2), `Q_8`** (plan item G.25, `sha_Q8`): `Ш_cyc(Q_8) = H²(Q_8, 𝔽₂)`; every
2-cocycle is a coboundary on every cyclic subgroup. -/
theorem sha_Q8 : ShaCycTop (QuaternionGroup 2) := by
  intro f hf g
  -- normalize: `f' = f - f (1, 1)` differs from `f` by a constant coboundary
  set c := f (1, 1)
  let f' : QuaternionGroup 2 × QuaternionGroup 2 → ZMod 2 := fun q => f q - c
  have hf' : IsCocycleT f' := fun u v w => by
    simp only [f']
    linear_combination hf u v w
  have h0' : f' (1, 1) = 0 := sub_self c
  obtain ⟨x, hx⟩ := q8_isCoboundaryOnT_of_normalized f' hf' h0' g
  refine ⟨fun u => x u + c, fun u hu v hv => ?_⟩
  have := hx u hu v hv
  simp only [f'] at this
  linear_combination this

end GaloisGroups
