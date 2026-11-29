import Mathlib
import GaloisGroups.E2E.Interface.Statements

/-!
# Sanity checks for the interface definitions (plan §3.3, acceptance of WP-0)

Checks against definitions that are vacuous or wrong by a slip (plan §4.1): each definition is shown
to contain the expected elements or to have the expected size on a small case, and literature
statements are checked on an example where this is cheap.

* `coordPerm_mem_wreathProd`, `wreathProd_one_eq_top`: coordinate permutations lie in
  `Sym(Δ) ≀ S_r`, and `Sym(Δ) ≀ S_1 = Sym(Δ^1)`.
* `isCameron_cameronTop`: `S_m ≀ S_r` on `Δ_{m,k}^r` is a Cameron group of type `(m, k, r)`, so
  `IsCameron` is satisfiable under the conditions of Definition 2.6.
* `card_kset_five_two`: `|Δ_{5,2}| = 10`.
* `sixTransitive_top`: `S_8` satisfies the hypothesis and the conclusion of `SixTransitiveGiant`.
* `NFData.rat_valid`, `NFData.rat_field`: the presentation of `ℚ` is valid and gives `ℚ ⊆ ℂ`.
* `card_GLV_F2_three`, `SLV_eq_GLV_F2`, `card_projImage_F2`, `card_PSL_F2_three`: `|GL_3(2)| = 168`,
  `SL = GL` over `𝔽₂`, the group induced on `ℙ(W)` over `𝔽₂` has the order of the linear group, so
  `|PSL_3(2)| = 168` on the seven points of `ℙ(𝔽₂³)`.
* `AGL_eq_repo`: over `𝔽₂`, `AGL` is the repository's `AGL`.
* `omegaPlusOne`, `omegaMinusOne`: for `d = 1`, `ab ∈ Ω^+` and `ab + a + b ∈ Ω^-`.
-/

namespace GaloisGroups.E2E

open Equiv MulAction Polynomial

theorem coordPerm_mem_wreathProd {Δ : Type*} {r : ℕ} (τ : Perm (Fin r)) :
    Equiv.arrowCongr τ (Equiv.refl Δ) ∈ wreathProd Δ r :=
  mem_wreathProd.2 ⟨τ, 1, fun z l => by simp [Equiv.arrowCongr_apply]⟩

theorem wreathProd_one_eq_top (Δ : Type*) : wreathProd Δ 1 = ⊤ := by
  refine eq_top_iff.2 fun g _ => mem_wreathProd.2
    ⟨1, fun _ => (Equiv.funUnique (Fin 1) Δ).permCongr g, fun z l => ?_⟩
  have hz : (Equiv.funUnique (Fin 1) Δ).symm (z l) = z :=
    funext fun i => by rw [Subsingleton.elim i l]; rfl
  change g z l = (g ((Equiv.funUnique (Fin 1) Δ).symm (z l))) default
  rw [hz]
  exact congrArg (g z) (Subsingleton.elim l default)

theorem map_permCongrHom_refl {α : Type*} (H : Subgroup (Perm α)) :
    H.map (permCongrHom (Equiv.refl α)).toMonoidHom = H := by
  have : (permCongrHom (Equiv.refl α)).toMonoidHom = MonoidHom.id _ := by
    ext g x
    rfl
  rw [this, Subgroup.map_id]

theorem cameronBase_le_cameronTop (m k r : ℕ) : cameronBase m k r ≤ cameronTop m k r :=
  (baseGroup_le_productGroup _ r).trans (productGroup_mono (Subgroup.map_le_range _ _) r)

/-- `S_m ≀ S_r` on `Δ_{m,k}^r` is a Cameron group of type `(m, k, r)`. -/
theorem isCameron_cameronTop {m k r : ℕ} (hk : 1 ≤ k) (hm : 2 * k < m) (hr : 1 ≤ r)
    (hkr : (k, r) ≠ (1, 1)) : IsCameron (cameronTop m k r) m k r := by
  refine ⟨hk, hm, hr, hkr, Equiv.refl _, ?_, ?_⟩
  · rw [map_permCongrHom_refl]
    exact cameronBase_le_cameronTop m k r
  · rw [map_permCongrHom_refl]

theorem card_kset_five_two : Fintype.card (KSet 5 2) = 10 := by
  decide

/-- `S_8` is `6`-transitive and a giant, as `SixTransitiveGiant` requires. -/
theorem sixTransitive_top :
    IsMultiplyPretransitive (⊤ : Subgroup (Perm (Fin 8))) (Fin 8) 6 ∧
      IsGiant (⊤ : Subgroup (Perm (Fin 8))) := by
  refine ⟨⟨fun x y => ?_⟩, le_top⟩
  have := Equiv.Perm.isMultiplyPretransitive (Fin 8) 6
  obtain ⟨g, hg⟩ := exists_smul_eq (Perm (Fin 8)) x y
  exact ⟨⟨g, Subgroup.mem_top g⟩, hg⟩

theorem NFData.rat_valid : NFData.rat.Valid := by
  have hroots : ∀ θ : ℂ, θ ∈ NFData.rat.nearRoots ↔ θ = 0 := by
    intro θ
    simp [NFData.nearRoots, NFData.rat, toC, fQ, Polynomial.mem_rootSet, Polynomial.X_ne_zero]
    intro h
    subst h
    norm_num
    rw [show ({ re := 0, im := 0 } : ℂ) = 0 from rfl, norm_zero]
    norm_num
  refine ⟨monic_X, irreducible_X, ⟨0, (hroots 0).2 rfl, fun θ h => (hroots θ).1 h⟩⟩

theorem NFData.rat_gen : NFData.rat.gen = 0 := by
  have h := NFData.gen_mem_nearRoots _ NFData.rat_valid
  simp [NFData.nearRoots, NFData.rat, fQ, Polynomial.mem_rootSet, Polynomial.X_ne_zero] at h
  exact h.1

theorem NFData.rat_field : NFData.rat.field = ⊥ := by
  rw [NFData.field, NFData.rat_gen]
  simp

/-! ### Linear and projective groups over `𝔽₂` -/

section F2

open Projectivization

open scoped LinearAlgebra.Projectivization

theorem card_GLV_eq (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    Nat.card (GLV K V) = Nat.card (V ≃ₗ[K] V) :=
  (Nat.card_congr (MonoidHom.ofInjective (linearToPerm_injective K V)).toEquiv).symm

/-- `|GL_3(2)| = 168`, for the permutation group `GLV`. -/
theorem card_GLV_F2_three : Nat.card (GLV (ZMod 2) (Fin 3 → ZMod 2)) = 168 := by
  rw [card_GLV_eq,
    ← Nat.card_congr (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (Fin 3 → ZMod 2)).toEquiv,
    ← Nat.card_congr (Matrix.GeneralLinearGroup.toLin (n := Fin 3) (R := ZMod 2)).toEquiv,
    Matrix.card_GL_field]
  simp [ZMod.card, Fin.prod_univ_succ]

/-- Over `𝔽₂` every linear automorphism has determinant one. -/
theorem SLV_eq_GLV_F2 (W : Type*) [AddCommGroup W] [Module (ZMod 2) W] :
    SLV (ZMod 2) W = GLV (ZMod 2) W := by
  refine le_antisymm (SLV_le_GLV _ _) ?_
  rintro g ⟨L, rfl⟩
  have h01 : ∀ e : ZMod 2, e ≠ 0 → e = 1 := by decide
  exact ⟨L, MonoidHom.mem_ker.2 (Units.ext (h01 _ (LinearEquiv.det L).ne_zero)), rfl⟩

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]

/-- Over `𝔽₂`, a permutation of `W` fixing `0` induces a permutation of the points of `ℙ(W)`. -/
noncomputable def projPermF2 (g : Perm W) (h0 : g 0 = 0) : Perm (ℙ (ZMod 2) W) :=
  projF2Equiv.symm.trans ((g.subtypePerm fun _ => g.injective.ne_iff' h0).trans projF2Equiv)

theorem projPermF2_mk (g : Perm W) (h0 : g 0 = 0) {v : W} (hv : v ≠ 0) :
    projPermF2 g h0 (mk (ZMod 2) v hv) = mk (ZMod 2) (g v) ((g.injective.ne_iff' h0).2 hv) := by
  have e : (projF2Equiv (W := W)).symm (mk (ZMod 2) v hv) = ⟨v, hv⟩ :=
    projF2Equiv.symm_apply_eq.2 rfl
  simp only [projPermF2, Equiv.trans_apply, e]
  rfl

/-- Over `𝔽₂`, the group induced on the points of `ℙ(W)` by a group `S` fixing `0` has the order
of `S`. -/
theorem card_projImage_F2 (S : Subgroup (Perm W)) (h0 : ∀ g ∈ S, g 0 = 0) :
    Nat.card (projImage (ZMod 2) W S h0) = Nat.card S := by
  let Φ : S → projImage (ZMod 2) W S h0 := fun g =>
    ⟨projPermF2 g.1 (h0 g.1 g.2), g.1, g.2, fun v hv => ⟨_, projPermF2_mk _ _ hv⟩⟩
  have hΦ : Function.Bijective Φ := by
    constructor
    · intro g h hgh
      have key : ∀ p, projPermF2 g.1 (h0 g.1 g.2) p = projPermF2 h.1 (h0 h.1 h.2) p := fun p =>
        congrArg (fun π : projImage (ZMod 2) W S h0 => (π : Perm (ℙ (ZMod 2) W)) p) hgh
      refine Subtype.ext (Equiv.ext fun v => ?_)
      by_cases hv : v = 0
      · rw [hv, h0 g.1 g.2, h0 h.1 h.2]
      · have := key (mk (ZMod 2) v hv)
        rw [projPermF2_mk, projPermF2_mk, mk_eq_mk_F2] at this
        exact this
    · rintro ⟨π, g, hg, hπ⟩
      refine ⟨⟨g, hg⟩, Subtype.ext (Equiv.ext fun p => ?_)⟩
      obtain ⟨hp', e⟩ := hπ p.rep p.rep_ne_zero
      change projPermF2 g (h0 g hg) p = π p
      conv_lhs => rw [← mk_rep p]
      conv_rhs => rw [← mk_rep p]
      rw [projPermF2_mk, e]
  exact (Nat.card_congr (Equiv.ofBijective Φ hΦ)).symm

/-- `|PSL_3(2)| = 168` on the seven points of `ℙ(𝔽₂³)`. -/
theorem card_PSL_F2_three : Nat.card (PSL (ZMod 2) (Fin 3 → ZMod 2)) = 168 := by
  rw [PSL, card_projImage_F2]
  have : Nat.card (SLV (ZMod 2) (Fin 3 → ZMod 2)) = Nat.card (GLV (ZMod 2) (Fin 3 → ZMod 2)) := by
    rw [SLV_eq_GLV_F2]
  rw [this, card_GLV_F2_three]

/-- Over `𝔽₂`, `AGL` agrees with the repository's `AGL` (`A3Correct`). -/
theorem AGL_eq_repo (W : Type*) [AddCommGroup W] [Module (ZMod 2) W] :
    AGL (ZMod 2) W = _root_.GaloisGroups.AGL W := by
  ext σ
  rw [_root_.GaloisGroups.mem_AGL]
  constructor
  · rintro ⟨g, ⟨L, rfl⟩, b, h⟩
    refine ⟨L, fun v => ?_⟩
    rw [h v, h 0]
    change L v + b = L v + (L 0 + b)
    rw [map_zero, zero_add]
  · rintro ⟨L, hL⟩
    exact ⟨linearToPerm _ _ L, ⟨L, rfl⟩, σ 0, hL⟩

end F2
/-! ### `Ω^ε` for `d = 1` -/

/-- `Q(a, b) = ab` on `𝔽₂ × 𝔽₂`: three zeros, type `+`. -/
def sanityQplus (x : (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2)) : ZMod 2 := x.1 0 * x.2 0

/-- `Q(a, b) = ab + a + b`: one zero, type `-`. -/
def sanityQminus (x : (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2)) : ZMod 2 :=
  x.1 0 * x.2 0 + x.1 0 + x.2 0

/-- `Ω^+` for `d = 1` contains `ab` (`2^{2d-1} + 2^{d-1} = 3` zeros). -/
def omegaPlusOne : OmegaEps (stdSympF2 1) 1 1 :=
  ⟨⟨sanityQplus, by decide⟩, by decide⟩

/-- `Ω^-` for `d = 1` contains `ab + a + b` (`2^{2d-1} - 2^{d-1} = 1` zero). -/
def omegaMinusOne : OmegaEps (stdSympF2 1) 1 (-1) :=
  ⟨⟨sanityQminus, by decide⟩, by decide⟩
end GaloisGroups.E2E
