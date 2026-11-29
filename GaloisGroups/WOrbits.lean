import Mathlib

/-!
# Proposition W: equal orbits on short tuples

Let `X` be a finite set and `K` a field. A vector `v : X → K` defines the linear form
`u ↦ ∑ₓ u x * v x`; for a subspace `R ≤ K^X` let `ann R` be the set of vectors orthogonal to `R`.
A pair `(v, σ)` with `v : X → K` and `σ` a permutation of `X` acts on `X × K` by
`(x, ε) ↦ (σ x, ε + v (σ x))` (`wrAct`). For `K = ZMod 2` these are the elements of `C₂ ≀ Sym X`,
and for a set `W` of permutations the elements `wrAct v σ` with `v ∈ ann R` and `σ ∈ W` form the
group `G_R = R^⊥ ⋊ W` of Proposition W (when `R` is `W`-invariant and `W` is a group).

* `exists_ann_agree`: if `v` is orthogonal to every vector of `R` supported in `T`, then some
  `v' ∈ ann R` agrees with `v` on `T`.
* `same_orbits`: if `R₁ ≤ R₂` and every vector of `R₂` supported in a set of at most `k` points lies
  in `R₁`, then `G_{R₁}` and `G_{R₂}` have the same orbits on `k`-tuples of points.
* `inf_suppIn_le_of_weight`: the hypothesis holds if every vector of `R₂` outside `R₁` has more than
  `k` nonzero coordinates.
* `W_same_orbits`: for the leaves `X = 𝔽₂^r × 𝔽₂` of a binary tree of height `r + 1`
  (`n = 2^(r+1)` leaves, `N = 2n` points), `R₁ = V_{n/2}` (the functions of the first `r` bits,
  `Vlow`) and `R₂ = V_{n/2+1}` (adding the last bit, `Vhigh`), the groups `G_{R₁}` and `G_{R₂}` have
  the same orbits on `k`-tuples for every `k < 2^r = N/4`. The weight bound used is
  `Vhigh_weight`: every vector of `V_{n/2+1}` outside `V_{n/2}` has at least `2^r` nonzero
  coordinates.
-/

namespace GaloisGroups

open Finset

section General

variable {K X : Type*} [Field K] [Fintype X] [DecidableEq X]

/-- The vectors orthogonal to `R` for the pairing `⟨u, v⟩ = ∑ₓ u x * v x`. -/
def ann (R : Submodule K (X → K)) : Set (X → K) := {v | ∀ u ∈ R, ∑ x, u x * v x = 0}

/-- The vectors supported in `T`. -/
def suppIn (T : Finset X) : Submodule K (X → K) where
  carrier := {u | ∀ x, x ∉ T → u x = 0}
  add_mem' := by
    intro a b ha hb x hx
    simp [ha x hx, hb x hx]
  zero_mem' := by
    intro x _
    rfl
  smul_mem' := by
    intro c a ha x hx
    simp [ha x hx]

omit [Fintype X] in
theorem single_mem_suppIn {T : Finset X} {x : X} (hx : x ∈ T) :
    (Pi.single x (1 : K) : X → K) ∈ suppIn T := by
  intro y hy
  have hyx : y ≠ x := fun h => hy (h ▸ hx)
  simp [hyx]

/-- The linear form `u ↦ ∑ₓ u x * v x`. -/
def pairing (v : X → K) : Module.Dual K (X → K) where
  toFun u := ∑ x, u x * v x
  map_add' a b := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.mul_sum, mul_assoc]

theorem pairing_single (v : X → K) (x : X) : pairing v (Pi.single x 1) = v x := by
  simp [pairing, Pi.single_apply]

/-- A linear form on `K^X` is the pairing with its values on the standard basis. -/
theorem dual_eq_sum (ψ : Module.Dual K (X → K)) (u : X → K) :
    ψ u = ∑ x, u x * ψ (Pi.single x 1) := by
  rw [LinearMap.pi_apply_eq_sum_univ ψ u]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_eq_mul]
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

/-- **Extension of orthogonal vectors.** If `v` is orthogonal to the vectors of `R` supported in
`T`, then some vector orthogonal to all of `R` agrees with `v` on `T`. -/
theorem exists_ann_agree (R : Submodule K (X → K)) (T : Finset X) (v : X → K)
    (hv : ∀ u ∈ R, u ∈ suppIn T → ∑ x, u x * v x = 0) :
    ∃ v' ∈ ann R, ∀ x ∈ T, v' x = v x := by
  have h1 : pairing v ∈ (R ⊓ suppIn T).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro u hu
    exact hv u (Submodule.mem_inf.1 hu).1 (Submodule.mem_inf.1 hu).2
  rw [Subspace.dualAnnihilator_inf_eq, Submodule.mem_sup] at h1
  obtain ⟨ψ, hψ, χ, hχ, hsum⟩ := h1
  refine ⟨fun x => ψ (Pi.single x 1), ?_, ?_⟩
  · intro u hu
    rw [← dual_eq_sum ψ u]
    exact (Submodule.mem_dualAnnihilator ψ).1 hψ u hu
  · intro x hx
    have hχx : χ (Pi.single x 1) = 0 :=
      (Submodule.mem_dualAnnihilator χ).1 hχ _ (single_mem_suppIn hx)
    calc ψ (Pi.single x 1) = (ψ + χ) (Pi.single x 1) := by
          rw [LinearMap.add_apply, hχx, add_zero]
      _ = pairing v (Pi.single x 1) := by rw [hsum]
      _ = v x := pairing_single v x

/-- The action of `(v, σ)` on `X × K`: `(x, ε) ↦ (σ x, ε + v (σ x))`. -/
def wrAct (v : X → K) (σ : Equiv.Perm X) (p : X × K) : X × K := (σ p.1, p.2 + v (σ p.1))

theorem exists_ann_agree_tuple {R₁ R₂ : Submodule K (X → K)} {k : ℕ}
    (h : ∀ T : Finset X, T.card ≤ k → R₂ ⊓ suppIn T ≤ R₁)
    {v : X → K} (hv : v ∈ ann R₁) (σ : Equiv.Perm X) (t : Fin k → X × K) :
    ∃ v' ∈ ann R₂, (fun i => wrAct v' σ (t i)) = fun i => wrAct v σ (t i) := by
  set T : Finset X := Finset.univ.image (fun i => σ (t i).1) with hT
  have hTk : T.card ≤ k := by
    calc T.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := by simp
  obtain ⟨v', hv', hagree⟩ := exists_ann_agree R₂ T v
    (fun u hu hsupp => hv u (h T hTk (Submodule.mem_inf.2 ⟨hu, hsupp⟩)))
  refine ⟨v', hv', funext fun i => ?_⟩
  have hi : σ (t i).1 ∈ T := Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
  simp only [wrAct, hagree _ hi]

/-- **Equal orbits.** Let `R₁ ≤ R₂`, and suppose every vector of `R₂` supported in a set of at most
`k` points lies in `R₁`. Then for every set `W` of permutations of `X` and every `k`-tuple `t` of
points of `X × K`, the images of `t` under the maps `wrAct v σ` with `v ∈ ann R₁, σ ∈ W` are the
same as under those with `v ∈ ann R₂, σ ∈ W`. -/
theorem same_orbits {R₁ R₂ : Submodule K (X → K)} (h12 : R₁ ≤ R₂) {k : ℕ}
    (h : ∀ T : Finset X, T.card ≤ k → R₂ ⊓ suppIn T ≤ R₁) (W : Set (Equiv.Perm X))
    (t : Fin k → X × K) :
    {s | ∃ v ∈ ann R₁, ∃ σ ∈ W, s = fun i => wrAct v σ (t i)} =
      {s | ∃ v ∈ ann R₂, ∃ σ ∈ W, s = fun i => wrAct v σ (t i)} := by
  ext s
  constructor
  · rintro ⟨v, hv, σ, hσ, rfl⟩
    obtain ⟨v', hv', he⟩ := exists_ann_agree_tuple h hv σ t
    exact ⟨v', hv', σ, hσ, he.symm⟩
  · rintro ⟨v, hv, σ, hσ, rfl⟩
    exact ⟨v, fun u hu => hv u (h12 hu), σ, hσ, rfl⟩

/-- The hypothesis of `same_orbits` holds when every vector of `R₂` outside `R₁` has more than `k`
nonzero coordinates. -/
theorem inf_suppIn_le_of_weight [DecidableEq K] {R₁ R₂ : Submodule K (X → K)} {k : ℕ}
    (hw : ∀ u ∈ R₂, u ∉ R₁ → k < (univ.filter fun x => u x ≠ 0).card) (T : Finset X)
    (hT : T.card ≤ k) : R₂ ⊓ suppIn T ≤ R₁ := by
  intro u hu
  obtain ⟨hu2, huT⟩ := Submodule.mem_inf.1 hu
  by_contra hu1
  have h1 := hw u hu2 hu1
  have h2 : (univ.filter fun x => u x ≠ 0) ⊆ T := by
    intro x hx
    by_contra hxT
    exact (Finset.mem_filter.1 hx).2 (huT x hxT)
  have := Finset.card_le_card h2
  omega

end General

/-! ### The critical layer of the binary tree -/

section Tree

variable (r : ℕ)

/-- `V_{n/2}` for the binary tree with leaves `𝔽₂^r × 𝔽₂`: the functions of the first `r` bits. -/
def Vlow : Submodule (ZMod 2) ((Fin r → ZMod 2) × ZMod 2 → ZMod 2) where
  carrier := {u | ∀ x, u (x, 0) = u (x, 1)}
  add_mem' := by
    intro a b ha hb x
    simp only [Pi.add_apply, ha x, hb x]
  zero_mem' := by
    intro x
    rfl
  smul_mem' := by
    intro c a ha x
    simp only [Pi.smul_apply, ha x]

/-- `V_{n/2+1}`: `V_{n/2}` together with the last bit, i.e. the functions `u` for which
`u (x, 1) - u (x, 0)` does not depend on `x`. -/
def Vhigh : Submodule (ZMod 2) ((Fin r → ZMod 2) × ZMod 2 → ZMod 2) where
  carrier := {u | ∀ x y, u (x, 1) - u (x, 0) = u (y, 1) - u (y, 0)}
  add_mem' := by
    intro a b ha hb x y
    simp only [Pi.add_apply]
    have h1 := ha x y
    have h2 := hb x y
    calc a (x, 1) + b (x, 1) - (a (x, 0) + b (x, 0))
        = (a (x, 1) - a (x, 0)) + (b (x, 1) - b (x, 0)) := by ring
      _ = (a (y, 1) - a (y, 0)) + (b (y, 1) - b (y, 0)) := by rw [h1, h2]
      _ = a (y, 1) + b (y, 1) - (a (y, 0) + b (y, 0)) := by ring
  zero_mem' := by
    intro x y
    rfl
  smul_mem' := by
    intro c a ha x y
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_sub, ← mul_sub, ha x y]

theorem Vlow_le_Vhigh : Vlow r ≤ Vhigh r := by
  intro u hu x y
  have hu' : ∀ z, u (z, 0) = u (z, 1) := hu
  rw [show u (x, 1) = u (x, 0) from (hu' x).symm, show u (y, 1) = u (y, 0) from (hu' y).symm,
    sub_self, sub_self]

/-- **Weight of the critical layer.** Every vector of `V_{n/2+1}` outside `V_{n/2}` has at least
`2^r` nonzero coordinates, half of the `2^(r+1)` leaves. -/
theorem Vhigh_weight {u : (Fin r → ZMod 2) × ZMod 2 → ZMod 2} (hu : u ∈ Vhigh r)
    (hu' : u ∉ Vlow r) : 2 ^ r ≤ (univ.filter fun p => u p ≠ 0).card := by
  -- the difference `u (x, 1) - u (x, 0)` is a constant `c`, and `c ≠ 0`
  have hc : ∀ x, u (x, 1) - u (x, 0) ≠ 0 := by
    intro x hx
    apply hu'
    intro y
    have h1 : u (y, 1) - u (y, 0) = 0 := by rw [← hu x y, hx]
    exact (sub_eq_zero.1 h1).symm
  let f : (Fin r → ZMod 2) → (Fin r → ZMod 2) × ZMod 2 :=
    fun x => if u (x, 0) = 0 then (x, 1) else (x, 0)
  have hf : ∀ x, f x ∈ univ.filter fun p => u p ≠ 0 := by
    intro x
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_cases h0 : u (x, 0) = 0
    · have hfx : f x = (x, 1) := ite_eq_left h0
      rw [hfx]
      intro h1
      exact hc x (by rw [h0, h1, sub_zero])
    · have hfx : f x = (x, 0) := ite_eq_right h0
      rw [hfx]
      exact h0
  have hinj : Set.InjOn f (univ : Finset (Fin r → ZMod 2)) := by
    intro x _ y _ hxy
    have h1 : (f x).1 = (f y).1 := congrArg Prod.fst hxy
    by_cases hx0 : u (x, 0) = 0 <;> by_cases hy0 : u (y, 0) = 0 <;> simp_all [f]
  have hcard := Finset.card_le_card_of_injOn f (fun x _ => hf x) hinj
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
  exact hcard

/-- **Proposition W, equal orbits.** For the binary tree with `2^(r+1)` leaves, the groups
`G₁ = V_{n/2}^⊥ ⋊ W` and `G₂ = V_{n/2+1}^⊥ ⋊ W` (any set `W` of permutations of the leaves) have the
same orbits on `k`-tuples of points for every `k < 2^r = N/4`. -/
theorem W_same_orbits {k : ℕ} (hk : k < 2 ^ r) (W : Set (Equiv.Perm ((Fin r → ZMod 2) × ZMod 2)))
    (t : Fin k → ((Fin r → ZMod 2) × ZMod 2) × ZMod 2) :
    {s | ∃ v ∈ ann (Vlow r), ∃ σ ∈ W, s = fun i => wrAct v σ (t i)} =
      {s | ∃ v ∈ ann (Vhigh r), ∃ σ ∈ W, s = fun i => wrAct v σ (t i)} :=
  same_orbits (Vlow_le_Vhigh r)
    (inf_suppIn_le_of_weight (fun _u hu hu' => lt_of_lt_of_le hk (Vhigh_weight r hu hu'))) W t

end Tree

end GaloisGroups
