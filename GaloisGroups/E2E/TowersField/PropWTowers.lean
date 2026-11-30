import Mathlib
import GaloisGroups.PropW
import GaloisGroups.E2E.Towers.TowerGalois
import GaloisGroups.E2E.Interface.Literature

/-!
# Proposition W for towers (plan items G.18–G.20)

The repository's `propWG1 r`, `propWG2 r` (`= V_low^⊥ ⋊ W`, `V_high^⊥ ⋊ W` with `W = treeW r`, the paper's
`G_1, G_2` for `W_{r+1}`) act on `2^{r+2}` points.

* `treeW_le_wreathW`: relabelling `(x, t) ↦ snoc x t`, `treeW r` is a subgroup of `W_{r+1}`
  (its generators preserve prefixes); so `treeW r` is a `2`-group (`treeW_isPGroup`).
* `propWG_isPGroup`: `G_1, G_2` are `2`-groups, hence solvable.
* `propW_realized` (G.18): under `Shafarevich` [Saf54, SW98], `G_1` and `G_2` are Galois groups of finite
  Galois extensions of `ℚ` inside `ℂ`.
* `propWG_top` (G.19, group side): the image of `G_i` on the points of the first `r + 1` levels is all of
  `W = treeW r`, and its kernel is the base group `{(v, 1) : v ∈ R^⊥}` (`R = V_low`, resp. `V_high`). The
  identification of the top relation module of a realizing tower with `R` is Kummer duality
  (`kummer_quadratic_duality`) applied to this base group; this package proves G.19 in the group form.
* `separating_index`, `separating_fixedField` (G.20): a separating relation `u ∈ V_high \ V_low` has a
  `W`-orbit of size `2^{2^r}` (`= 2^{N/4}`), so its stabilizer has index `2^{2^r}`; for an equivariant
  family `δ` of elements of a Galois extension with group `W`, the product `γ_u` over the support of `u`
  lies in the fixed field of the stabilizer, of degree `2^{2^r}`.
-/

namespace GaloisGroups.E2E.TowersField

open GaloisGroups

variable {r : ℕ}

/-! ### `treeW r ≤ W_{r+1}` -/

/-- `(x, t) ↦ snoc x t`. -/
def leafEquiv (r : ℕ) : (Fin r → ZMod 2) × ZMod 2 ≃ (Fin (r + 1) → ZMod 2) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => ZMod 2)

theorem leafEquiv_apply (p : (Fin r → ZMod 2) × ZMod 2) : leafEquiv r p = Fin.snoc p.1 p.2 := rfl

theorem leafEquiv_symm_apply (x : Fin (r + 1) → ZMod 2) :
    (leafEquiv r).symm x = (Fin.init x, x (Fin.last r)) := rfl

/-- The relabelling as a homomorphism of permutation groups. -/
def leafHom (r : ℕ) : Equiv.Perm ((Fin r → ZMod 2) × ZMod 2) →* Equiv.Perm (Fin (r + 1) → ZMod 2) :=
  (Equiv.permCongrHom (leafEquiv r)).toMonoidHom

theorem leafHom_apply (g : Equiv.Perm ((Fin r → ZMod 2) × ZMod 2)) (x : Fin (r + 1) → ZMod 2) :
    leafHom r g x = leafEquiv r (g ((leafEquiv r).symm x)) := rfl

theorem leafHom_injective : Function.Injective (leafHom r) :=
  (Equiv.permCongrHom (leafEquiv r)).injective

theorem agree_init {i : ℕ} {x x' : Fin (r + 1) → ZMod 2} (h : AgreeBelow i x x') (m : Fin r)
    (hm : (m : ℕ) < i) : Fin.init x m = Fin.init x' m := h (Fin.castSucc m) hm

theorem preserves_topFlip (j : Fin r) (η : ({l : Fin r // l < j} → ZMod 2) → ZMod 2) :
    PreservesPrefixes (leafHom r (topFlip j η)) := by
  intro i hi x x' h l hl
  simp only [leafHom_apply, leafEquiv_symm_apply, topFlip_apply, leafEquiv_apply]
  revert hl
  refine Fin.lastCases ?_ (fun m => ?_) l <;> intro hl
  · simp only [Fin.snoc_last]; exact h _ hl
  · simp only [Fin.snoc_castSucc, levelFlip_apply]
    have hm : (m : ℕ) < i := by simpa using hl
    by_cases hmj : m = j
    · subst hmj
      simp only [Function.update_self]
      have hb : below m (Fin.init x) = below m (Fin.init x') := by
        funext l'
        exact agree_init h l' (lt_trans l'.2 hm)
      rw [hb, agree_init h m hm]
    · simp only [Function.update_of_ne hmj]
      exact agree_init h m hm

theorem preserves_botFlip (η : (Fin r → ZMod 2) → ZMod 2) :
    PreservesPrefixes (leafHom r (botFlip η)) := by
  intro i hi x x' h l hl
  simp only [leafHom_apply, leafEquiv_symm_apply, botFlip_apply, leafEquiv_apply]
  revert hl
  refine Fin.lastCases ?_ (fun m => ?_) l <;> intro hl
  · simp only [Fin.snoc_last]
    have hl' : r < i := by simpa using hl
    have hinit : Fin.init x = Fin.init x' := funext fun m => agree_init h m (by omega)
    rw [hinit, h (Fin.last r) hl]
  · simp only [Fin.snoc_castSucc]
    exact agree_init h m (by simpa using hl)

/-- **`treeW r ≤ W_{r+1}`** after relabelling. -/
theorem treeW_le_wreathW : (treeW r).map (leafHom r) ≤ wreathW (r + 1) := by
  rw [treeW, MonoidHom.map_closure, Subgroup.closure_le]
  rintro _ ⟨g, hg | hg, rfl⟩
  · obtain ⟨j, η, rfl⟩ := hg
    apply mem_wreathW_of_prefix (preserves_topFlip j η)
    rw [← map_inv, topFlip_inv]; exact preserves_topFlip j η
  · obtain ⟨η, rfl⟩ := hg
    apply mem_wreathW_of_prefix (preserves_botFlip η)
    rw [← map_inv, botFlip_inv]; exact preserves_botFlip η

/-- **`treeW r` is a `2`-group.** -/
theorem treeW_isPGroup : IsPGroup 2 (treeW r) := by
  have hc : Nat.card (treeW r) ∣ 2 ^ (2 ^ (r + 1) - 1) := by
    rw [← card_wreathW (r := r + 1)]
    have h1 : Nat.card (treeW r) = Nat.card ((treeW r).map (leafHom r)) :=
      Nat.card_congr ((treeW r).equivMapOfInjective _ leafHom_injective).toEquiv
    rw [h1]
    exact Subgroup.card_dvd_of_le treeW_le_wreathW
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hc
  exact IsPGroup.of_card ha

/-! ### `G_1`, `G_2` are `2`-groups, realized under Šafarevič (G.18) -/

section Wr

variable {X : Type*} [Fintype X]

theorem wrPerm_pow (v : X → ZMod 2) (σ : Equiv.Perm X) :
    ∀ k : ℕ, ∃ w : X → ZMod 2, wrPerm v σ ^ k = wrPerm w (σ ^ k) := by
  intro k
  induction k with
  | zero => exact ⟨0, by rw [pow_zero, pow_zero, wrPerm_one]⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w + fun x => v ((σ ^ k)⁻¹ x), ?_⟩
    rw [pow_succ, hw, wrPerm_mul, pow_succ]

theorem wrPerm_sq_one (w : X → ZMod 2) : wrPerm w 1 ^ 2 = 1 := by
  rw [sq, wrPerm_mul, mul_one, ← wrPerm_one (X := X) (K := ZMod 2)]
  congr 1
  funext x
  simp only [Pi.add_apply, inv_one, Equiv.Perm.one_apply, Pi.zero_apply]
  have : ∀ a : ZMod 2, a + a = 0 := by decide
  exact this _

theorem wrSub_isPGroup (W : Subgroup (Equiv.Perm X)) (hW : IsPGroup 2 W) (R : Submodule (ZMod 2) (X → ZMod 2))
    (hR : ∀ σ ∈ W, ∀ u ∈ R, (fun x => u (σ x)) ∈ R) : IsPGroup 2 (wrSub W R hR) := by
  rintro ⟨g, v, -, σ, hσ, rfl⟩
  obtain ⟨m, hm⟩ := hW ⟨σ, hσ⟩
  have hm' : σ ^ 2 ^ m = 1 := congrArg Subtype.val hm
  obtain ⟨w, hw⟩ := wrPerm_pow v σ (2 ^ m)
  refine ⟨m + 1, Subtype.ext ?_⟩
  change wrPerm v σ ^ 2 ^ (m + 1) = 1
  rw [pow_succ, pow_mul, hw, hm', wrPerm_sq_one]

end Wr

theorem propWG1_isPGroup : IsPGroup 2 (propWG1 r) := wrSub_isPGroup _ treeW_isPGroup _ _

theorem propWG2_isPGroup : IsPGroup 2 (propWG2 r) := wrSub_isPGroup _ treeW_isPGroup _ _

/-- **Proposition W, realization (G.18).** Under Šafarevič's theorem [Saf54, SW98], `G_1` and `G_2` are
Galois groups of finite Galois extensions of `ℚ` inside `ℂ`. -/
theorem propW_realized (hS : E2E.Shafarevich) :
    (∃ L : IntermediateField ℚ ℂ, FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧
        Nonempty ((L ≃ₐ[ℚ] L) ≃* propWG1 r)) ∧
      ∃ L : IntermediateField ℚ ℂ, FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧
        Nonempty ((L ≃ₐ[ℚ] L) ≃* propWG2 r) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI := (propWG1_isPGroup (r := r)).isNilpotent
  haveI := (propWG2_isPGroup (r := r)).isNilpotent
  exact ⟨hS (propWG1 r) inferInstance, hS (propWG2 r) inferInstance⟩

/-! ### The group side of G.19 -/

/-- **Proposition W, top and base (G.19, group side).** `G_1` maps onto `W = treeW r` on the first
`r + 1` levels, with kernel the base group `{(v, 1) : v ∈ V_low^⊥}`; likewise `G_2` with `V_high^⊥`. -/
theorem propWG_top :
    (∀ σ ∈ treeW r, wrPerm 0 σ ∈ propWG1 r) ∧ (∀ σ ∈ treeW r, wrPerm 0 σ ∈ propWG2 r) ∧
      (∀ v, wrPerm v 1 ∈ propWG1 r ↔ v ∈ ann (Vlow r)) ∧
      (∀ v, wrPerm v 1 ∈ propWG2 r ↔ v ∈ ann (Vhigh r)) := by
  refine ⟨fun σ hσ => ⟨0, zero_mem_ann _, σ, hσ, rfl⟩, fun σ hσ => ⟨0, zero_mem_ann _, σ, hσ, rfl⟩,
    fun v => ⟨?_, fun hv => ⟨v, hv, 1, Subgroup.one_mem _, rfl⟩⟩,
    fun v => ⟨?_, fun hv => ⟨v, hv, 1, Subgroup.one_mem _, rfl⟩⟩⟩
  · rintro ⟨v', hv', σ, -, h⟩
    rw [(wrPerm_injective h).1]; exact hv'
  · rintro ⟨v', hv', σ, -, h⟩
    rw [(wrPerm_injective h).1]; exact hv'

/-! ### A separating relation (G.20) -/

section Separating

theorem perm_apply_inv {Y : Type*} (σ : Equiv.Perm Y) (p : Y) : σ (σ⁻¹ p) = p := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

theorem perm_inv_apply {Y : Type*} (σ : Equiv.Perm Y) (p : Y) : σ⁻¹ (σ p) = p := by
  rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

variable (u : (Fin r → ZMod 2) × ZMod 2 → ZMod 2)

/-- The stabilizer in `W = treeW r` of a function of the leaves (acting by `u ↦ u ∘ σ`). -/
def stabU : Subgroup (treeW r) where
  carrier := {σ | (fun p => u (σ.1 p)) = u}
  one_mem' := rfl
  mul_mem' := by
    intro a b ha hb
    change (fun p => u (a.1 (b.1 p))) = u
    have hb' : ∀ p, u (b.1 p) = u p := fun p => congrFun hb p
    have ha' : ∀ p, u (a.1 p) = u p := fun p => congrFun ha p
    funext p
    rw [ha' (b.1 p), hb' p]
  inv_mem' := by
    intro a ha
    change (fun p => u ((a.1)⁻¹ p)) = u
    funext p
    have h : u (a.1 ((a.1)⁻¹ p)) = u ((a.1)⁻¹ p) := congrFun ha ((a.1)⁻¹ p)
    rw [perm_apply_inv] at h
    exact h.symm

theorem card_orbit_layer (hu : u ∈ Vhigh r) (hu' : u ∉ Vlow r) :
    Nat.card {u' | ∃ σ ∈ treeW r, u' = fun p => u (σ p)} = 2 ^ 2 ^ r := by
  rw [layer_eq_orbit hu hu']
  exact card_layer

/-- **The stabilizer of a separating relation has index `2^{2^r}`** (`= 2^{N/4}`). -/
theorem separating_index (hu : u ∈ Vhigh r) (hu' : u ∉ Vlow r) : (stabU u).index = 2 ^ 2 ^ r := by
  classical
  rw [← card_orbit_layer u hu hu', Subgroup.index]
  -- cosets of the stabilizer ↔ the orbit `{u ∘ σ}`
  let Φ : treeW r ⧸ stabU u → {u' | ∃ σ ∈ treeW r, u' = fun p => u (σ p)} :=
    Quotient.lift (fun σ : treeW r => ⟨fun p => u ((σ.1)⁻¹ p), σ.1⁻¹, (treeW r).inv_mem σ.2, rfl⟩)
      (by
        intro a b hab
        have h : a⁻¹ * b ∈ stabU u := QuotientGroup.leftRel_apply.mp hab
        apply Subtype.ext
        show (fun p => u ((a.1)⁻¹ p)) = (fun p => u ((b.1)⁻¹ p))
        funext p
        have h' : u ((a.1)⁻¹ (b.1 ((b.1)⁻¹ p))) = u ((b.1)⁻¹ p) := congrFun h ((b.1)⁻¹ p)
        rw [perm_apply_inv] at h'
        exact h')
  refine Nat.card_congr (Equiv.ofBijective Φ ⟨?_, ?_⟩)
  · intro q₁ q₂
    induction q₁ using QuotientGroup.induction_on with
    | H a =>
      induction q₂ using QuotientGroup.induction_on with
      | H b =>
        intro hab
        apply QuotientGroup.eq.mpr
        have h := congrArg Subtype.val hab
        change (fun p => u ((a.1)⁻¹ p)) = (fun p => u ((b.1)⁻¹ p)) at h
        change (fun p => u ((a⁻¹ * b).1 p)) = u
        funext p
        have h' : u ((a.1)⁻¹ (b.1 p)) = u ((b.1)⁻¹ (b.1 p)) := congrFun h ((b.1) p)
        rw [perm_inv_apply] at h'
        exact h'
  · rintro ⟨_, σ, hσ, rfl⟩
    refine ⟨QuotientGroup.mk ⟨σ⁻¹, (treeW r).inv_mem hσ⟩, Subtype.ext ?_⟩
    change (fun p => u ((σ⁻¹)⁻¹ p)) = _
    rw [inv_inv]

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]

/-- **The product over the support of a separating relation** lies in the fixed field of its
stabilizer, which has degree `2^{2^r}` over `F` (G.20), for any family `δ` of elements of a Galois
extension with group `W` that is equivariant. -/
theorem separating_fixedField (e : (L ≃ₐ[F] L) ≃* treeW r) (δ : (Fin r → ZMod 2) × ZMod 2 → L)
    (hδ : ∀ g p, g (δ p) = δ ((e g).1 p)) (hu : u ∈ Vhigh r) (hu' : u ∉ Vlow r) :
    (∏ p, δ p ^ (u p).val) ∈ IntermediateField.fixedField ((stabU u).comap e.toMonoidHom) ∧
      Module.finrank F (IntermediateField.fixedField ((stabU u).comap e.toMonoidHom)) =
        2 ^ 2 ^ r := by
  refine ⟨?_, ?_⟩
  · rw [IntermediateField.mem_fixedField_iff]
    intro g hg
    have hg' : (fun p => u ((e g).1 p)) = u := hg
    rw [map_prod]
    simp_rw [map_pow, hδ]
    exact Fintype.prod_equiv (e g).1 _ _ fun p => by rw [show u p = u ((e g).1 p) from (congrFun hg' p).symm]
  · set H := (stabU u).comap e.toMonoidHom
    have h1 := Module.finrank_mul_finrank F (IntermediateField.fixedField H) L
    rw [IntermediateField.finrank_fixedField_eq_card, ← IsGalois.card_aut_eq_finrank F L,
      ← H.card_mul_index] at h1
    have hpos : 0 < Nat.card H := Nat.card_pos
    have hidx : H.index = 2 ^ 2 ^ r := by
      rw [Subgroup.index_comap_of_surjective _ e.surjective]
      exact separating_index u hu hu'
    rw [mul_comm] at h1
    rw [← hidx]
    exact Nat.eq_of_mul_eq_mul_left hpos h1

end Separating

end GaloisGroups.E2E.TowersField
