import Mathlib
import GaloisGroups.PlaneAffine

/-!
# Correctness of the algorithm of Theorem A3, as a theorem about permutation groups

* `IsCompletion S x y z w`: `w ∉ {x,y,z}` is fixed by every element of `S` fixing `x, y, z`, and it
  is the only such point (the completion map the algorithm reads off the extra linear factor of
  `f` over `K₃`).
* `IsCompletion.map`: completions are equivariant under the group.
* **(a)** `a3_checks_imply_affine`: if the algorithm's checks pass, i.e. there is an identification
  `ι : Ω ≃ V` with an `𝔽₂`-space under which every completion is `x + y + z`, then every element of
  `G` is affine in these coordinates (`G ≤ AGL(V)`).
* **(b)** `AGL_completion`: in `AGL(V)` the stabiliser of three distinct points fixes **exactly** one
  further point, namely `x + y + z`; so for `G = AGL(V)` the checks pass with `φ(x,y,z) = x+y+z`.
* **(c)** `a3_output_eq`: with the classification of 3-transitive groups as a hypothesis
  (`AffineThreeTransitiveIsFull`: a 3-transitive group of affine maps is all of `AGL(V)`, true for
  `dim V ≥ 5` by Hering/CFSG), the algorithm's output `AGL(V)` equals the transported `G`.
-/

namespace GaloisGroups

section Completion

variable {Ω : Type*}

theorem perm_inv_apply_self (h : Equiv.Perm Ω) (a : Ω) : h⁻¹ (h a) = a := by
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]

theorem perm_apply_inv_self (h : Equiv.Perm Ω) (a : Ω) : h (h⁻¹ a) = a := by
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]

/-- `w` is the completion of the triple `x, y, z` with respect to the set of permutations `S`. -/
def IsCompletion (S : Set (Equiv.Perm Ω)) (x y z w : Ω) : Prop :=
  w ≠ x ∧ w ≠ y ∧ w ≠ z ∧
  (∀ g ∈ S, g x = x → g y = y → g z = z → g w = w) ∧
  (∀ w', w' ≠ x → w' ≠ y → w' ≠ z →
    (∀ g ∈ S, g x = x → g y = y → g z = z → g w' = w') → w' = w)

theorem IsCompletion.unique {S : Set (Equiv.Perm Ω)} {x y z w w' : Ω}
    (h : IsCompletion S x y z w) (h' : IsCompletion S x y z w') : w' = w :=
  h.2.2.2.2 w' h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1

/-- Completions are equivariant under the group. -/
theorem IsCompletion.map (G : Subgroup (Equiv.Perm Ω)) {x y z w : Ω}
    (hc : IsCompletion (G : Set (Equiv.Perm Ω)) x y z w) {h : Equiv.Perm Ω} (hh : h ∈ G) :
    IsCompletion (G : Set (Equiv.Perm Ω)) (h x) (h y) (h z) (h w) := by
  obtain ⟨hwx, hwy, hwz, hfix, huniq⟩ := hc
  refine ⟨fun e => hwx (h.injective e), fun e => hwy (h.injective e),
    fun e => hwz (h.injective e), ?_, ?_⟩
  · intro g hg h1 h2 h3
    have hg' : h⁻¹ * g * h ∈ G := G.mul_mem (G.mul_mem (G.inv_mem hh) hg) hh
    have key := hfix _ hg'
      (by simp only [Equiv.Perm.mul_apply, h1, perm_inv_apply_self])
      (by simp only [Equiv.Perm.mul_apply, h2, perm_inv_apply_self])
      (by simp only [Equiv.Perm.mul_apply, h3, perm_inv_apply_self])
    have := congrArg h key
    simpa only [Equiv.Perm.mul_apply, perm_apply_inv_self] using this
  · intro w' h1 h2 h3 hfix'
    have hu : h⁻¹ w' = w := by
      apply huniq
      · intro e; apply h1; rw [← e, perm_apply_inv_self]
      · intro e; apply h2; rw [← e, perm_apply_inv_self]
      · intro e; apply h3; rw [← e, perm_apply_inv_self]
      · intro g hg g1 g2 g3
        have hg' : h * g * h⁻¹ ∈ G := G.mul_mem (G.mul_mem hh hg) (G.inv_mem hh)
        have key := hfix' _ hg'
          (by simp only [Equiv.Perm.mul_apply, perm_inv_apply_self, g1])
          (by simp only [Equiv.Perm.mul_apply, perm_inv_apply_self, g2])
          (by simp only [Equiv.Perm.mul_apply, perm_inv_apply_self, g3])
        have := congrArg (fun a => h⁻¹ a) key
        simpa only [Equiv.Perm.mul_apply, perm_inv_apply_self] using this
    rw [← hu, perm_apply_inv_self]

end Completion

section Affine

variable {Ω V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- `σ` is affine: `σ v = L v + σ 0` for a linear automorphism `L`. -/
def IsAffineV (σ : Equiv.Perm V) : Prop := ∃ L : V ≃ₗ[ZMod 2] V, ∀ v, σ v = L v + σ 0

/-- Transport of permutations along `ι : Ω ≃ V`. -/
def transport (ι : Ω ≃ V) : Equiv.Perm Ω →* Equiv.Perm V where
  toFun g := (ι.symm.trans g).trans ι
  map_one' := by ext v; simp
  map_mul' g h := by ext v; simp [Equiv.Perm.mul_apply]

theorem transport_apply (ι : Ω ≃ V) (g : Equiv.Perm Ω) (v : V) :
    transport ι g v = ι (g (ι.symm v)) := rfl

/-- **(a)** If the checks pass, every element of `G` is affine in the coordinates `ι`. -/
theorem a3_checks_imply_affine (G : Subgroup (Equiv.Perm Ω)) (ι : Ω ≃ V)
    (hφ : ∀ x y z : V, x ≠ y → y ≠ z → x ≠ z →
      IsCompletion (G : Set (Equiv.Perm Ω)) (ι.symm x) (ι.symm y) (ι.symm z) (ι.symm (x + y + z))) :
    ∀ g ∈ G, IsAffineV (transport ι g) := by
  intro g hg
  apply affine_of_plane_map (transport ι g)
  intro x y z hxy hyz hxz
  set σ := transport ι g
  have hσ : ∀ v, ι.symm (σ v) = g (ι.symm v) := by
    intro v; simp [σ, transport_apply]
  have c1 := (hφ x y z hxy hyz hxz).map G hg
  have hxy' : σ x ≠ σ y := fun e => hxy (σ.injective e)
  have hyz' : σ y ≠ σ z := fun e => hyz (σ.injective e)
  have hxz' : σ x ≠ σ z := fun e => hxz (σ.injective e)
  have c2 := hφ (σ x) (σ y) (σ z) hxy' hyz' hxz'
  rw [hσ, hσ, hσ] at c2
  have := c2.unique c1
  have := congrArg ι this
  simpa [hσ, σ, transport_apply] using this

/-- The affine permutations form a subgroup `AGL(V)` of `Perm V`. -/
def AGL (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] : Subgroup (Equiv.Perm V) where
  carrier := {σ | IsAffineV σ}
  one_mem' := ⟨LinearEquiv.refl (ZMod 2) V, fun v => by simp⟩
  mul_mem' := by
    rintro σ τ ⟨L, hL⟩ ⟨M, hM⟩
    refine ⟨M.trans L, fun v => ?_⟩
    simp only [Equiv.Perm.mul_apply, LinearEquiv.trans_apply]
    rw [hL (τ v), hM v, hL (τ 0), map_add]
    abel
  inv_mem' := by
    rintro σ ⟨L, hL⟩
    refine ⟨L.symm, fun v => ?_⟩
    have key : ∀ u, σ⁻¹ u = L.symm u + σ⁻¹ 0 := by
      intro u
      have hu : σ (L.symm u + σ⁻¹ 0) = u := by
        rw [hL, map_add, LinearEquiv.apply_symm_apply]
        have h0 : σ (σ⁻¹ 0) = 0 := perm_apply_inv_self σ 0
        rw [hL] at h0
        rw [add_assoc, h0, add_zero]
      calc σ⁻¹ u = σ⁻¹ (σ (L.symm u + σ⁻¹ 0)) := by rw [hu]
        _ = L.symm u + σ⁻¹ 0 := perm_inv_apply_self _ _
    exact key v

theorem mem_AGL {σ : Equiv.Perm V} : σ ∈ AGL V ↔ IsAffineV σ := Iff.rfl

/-- **(b)** In `AGL(V)` the completion of distinct `x, y, z` is exactly `x + y + z`. -/
theorem AGL_completion (x y z : V) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    IsCompletion ((AGL V : Subgroup (Equiv.Perm V)) : Set (Equiv.Perm V)) x y z (x + y + z) := by
  classical
  obtain ⟨h4x, h4y, h4z⟩ := plane_fourth_ne hxy hyz hxz
  refine ⟨h4x, h4y, h4z, ?_, ?_⟩
  · rintro σ ⟨L, hL⟩ h1 h2 h3
    rw [hL] at h1 h2 h3 ⊢
    exact affine_fixes_fourth (L : V →ₗ[ZMod 2] V) (σ 0) x y z h1 h2 h3
  · intro w hwx hwy hwz hfix
    by_contra hw4
    -- coordinates centred at `x`
    set u := y + x
    set v := z + x
    set t := w + x
    have hu0 : u ≠ 0 := by
      intro e
      apply hxy
      calc x = x + (y + x) := by rw [show y + x = u from rfl, e, add_zero]
        _ = y := by rw [add_comm y x, ← add_assoc, add_self_zmod2, zero_add]
    let p : Submodule (ZMod 2) V := Submodule.span (ZMod 2) {u, v}
    have ht : t ∉ p := by
      intro htp
      obtain ⟨c, d, hcd⟩ := (Submodule.mem_span_pair).1 htp
      have hw : w = t + x := by
        rw [show t = w + x from rfl, add_assoc, add_self_zmod2, add_zero]
      have h01 : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide
      rcases h01 c with rfl | rfl <;> rcases h01 d with rfl | rfl
      · apply hwx
        rw [hw, ← hcd, zero_smul, zero_smul, add_zero, zero_add]
      · apply hwz
        rw [hw, ← hcd, zero_smul, zero_add, one_smul, show v = z + x from rfl, add_assoc,
          add_self_zmod2, add_zero]
      · apply hwy
        rw [hw, ← hcd, zero_smul, add_zero, one_smul, show u = y + x from rfl, add_assoc,
          add_self_zmod2, add_zero]
      · apply hw4
        rw [hw, ← hcd, one_smul, one_smul, show u = y + x from rfl, show v = z + x from rfl]
        calc y + x + (z + x) + x = x + y + z + (x + x) := by abel
          _ = x + y + z := by rw [add_self_zmod2, add_zero]
    obtain ⟨f, hft, hfp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ht inferInstance
    have hf0 : ∀ s ∈ p, f s = 0 := by
      intro s hs
      have : f s ∈ p.map f := Submodule.mem_map_of_mem hs
      rw [hfp] at this
      exact (Submodule.mem_bot _).1 this
    have hfu : f u = 0 := hf0 u (Submodule.subset_span (by simp))
    have hfv : f v = 0 := hf0 v (Submodule.subset_span (by simp))
    have hft1 : f t = 1 := by
      have key : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact key _ hft
    -- the transvection `T s = s + f s • u` is an involution
    let T₀ : V →ₗ[ZMod 2] V := LinearMap.id + f.smulRight u
    have hT₀ : ∀ s, T₀ s = s + f s • u := fun s => rfl
    have hinv : Function.Involutive T₀ := by
      intro s
      rw [hT₀, hT₀, map_add, map_smul, hfu, smul_zero, add_zero, add_assoc, ← add_smul,
        add_self_zmod2, zero_smul, add_zero]
    let T : V ≃ₗ[ZMod 2] V := LinearEquiv.ofInvolutive T₀ hinv
    have hT : ∀ s, T s = s + f s • u := fun s => rfl
    -- the affine map `σ s = T (s + x) + x`
    let σ : Equiv.Perm V := ((Equiv.addRight x).trans T.toEquiv).trans (Equiv.addRight x)
    have hσ : ∀ s, σ s = T (s + x) + x := fun s => rfl
    have hσaff : σ ∈ AGL V := by
      refine ⟨T, fun s => ?_⟩
      rw [hσ, hσ, map_add, zero_add, add_assoc]
    have hσx : σ x = x := by
      rw [hσ, add_self_zmod2, map_zero, zero_add]
    have hσy : σ y = y := by
      rw [hσ, hT, show y + x = u from rfl, hfu, zero_smul, add_zero, show u = y + x from rfl,
        add_assoc, add_self_zmod2, add_zero]
    have hσz : σ z = z := by
      rw [hσ, hT, show z + x = v from rfl, hfv, zero_smul, add_zero, show v = z + x from rfl,
        add_assoc, add_self_zmod2, add_zero]
    have hσw : σ w ≠ w := by
      intro e
      apply hu0
      have h1 : σ w = w + u := by
        rw [hσ, hT, show w + x = t from rfl, hft1, one_smul, show t = w + x from rfl]
        calc w + x + u + x = w + u + (x + x) := by abel
          _ = w + u := by rw [add_self_zmod2, add_zero]
      rw [h1] at e
      calc u = (w + w) + u := by rw [add_self_zmod2, zero_add]
        _ = (w + u) + w := by abel
        _ = w + w := by rw [e]
        _ = 0 := add_self_zmod2 w
    exact hσw (hfix σ hσaff hσx hσy hσz)

/-- **(b′)** For `G = AGL(V)` with `ι = id` the algorithm's checks pass. -/
theorem AGL_checks_pass :
    ∀ x y z : V, x ≠ y → y ≠ z → x ≠ z →
      IsCompletion ((AGL V : Subgroup (Equiv.Perm V)) : Set (Equiv.Perm V))
        ((Equiv.refl V).symm x) ((Equiv.refl V).symm y) ((Equiv.refl V).symm z)
        ((Equiv.refl V).symm (x + y + z)) :=
  fun x y z hxy hyz hxz => AGL_completion x y z hxy hyz hxz

/-- 3-transitivity of a subgroup of `Perm V`. -/
def ThreeTransitive (G : Subgroup (Equiv.Perm V)) : Prop :=
  ∀ x y z x' y' z' : V, x ≠ y → y ≠ z → x ≠ z → x' ≠ y' → y' ≠ z' → x' ≠ z' →
    ∃ g ∈ G, g x = x' ∧ g y = y' ∧ g z = z'

/-- Classification input (Hering / CFSG, for `dim V ≥ 5`): a 3-transitive group of affine maps is
all of `AGL(V)`. Taken as a hypothesis. -/
def AffineThreeTransitiveIsFull (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] : Prop :=
  ∀ G : Subgroup (Equiv.Perm V), G ≤ AGL V → ThreeTransitive G → AGL V ≤ G

/-- **(c)** The algorithm's output `AGL(V)` equals the transported Galois group. -/
theorem a3_output_eq (hClass : AffineThreeTransitiveIsFull V) (G : Subgroup (Equiv.Perm Ω))
    (ι : Ω ≃ V)
    (h3 : ∀ x y z x' y' z' : Ω, x ≠ y → y ≠ z → x ≠ z → x' ≠ y' → y' ≠ z' → x' ≠ z' →
      ∃ g ∈ G, g x = x' ∧ g y = y' ∧ g z = z')
    (hφ : ∀ x y z : V, x ≠ y → y ≠ z → x ≠ z →
      IsCompletion (G : Set (Equiv.Perm Ω)) (ι.symm x) (ι.symm y) (ι.symm z) (ι.symm (x + y + z))) :
    G.map (transport ι) = AGL V := by
  have hle : G.map (transport ι) ≤ AGL V := by
    rintro σ ⟨g, hg, rfl⟩
    exact a3_checks_imply_affine G ι hφ g hg
  have htr : ThreeTransitive (G.map (transport ι)) := by
    intro x y z x' y' z' hxy hyz hxz hxy' hyz' hxz'
    have i1 : ι.symm x ≠ ι.symm y := fun e => hxy (ι.symm.injective e)
    have i2 : ι.symm y ≠ ι.symm z := fun e => hyz (ι.symm.injective e)
    have i3 : ι.symm x ≠ ι.symm z := fun e => hxz (ι.symm.injective e)
    have i4 : ι.symm x' ≠ ι.symm y' := fun e => hxy' (ι.symm.injective e)
    have i5 : ι.symm y' ≠ ι.symm z' := fun e => hyz' (ι.symm.injective e)
    have i6 : ι.symm x' ≠ ι.symm z' := fun e => hxz' (ι.symm.injective e)
    obtain ⟨g, hg, g1, g2, g3⟩ := h3 _ _ _ _ _ _ i1 i2 i3 i4 i5 i6
    refine ⟨transport ι g, ⟨g, hg, rfl⟩, ?_, ?_, ?_⟩ <;>
      simp [transport_apply, g1, g2, g3]
  exact le_antisymm hle (hClass _ hle htr)

end Affine

end GaloisGroups
