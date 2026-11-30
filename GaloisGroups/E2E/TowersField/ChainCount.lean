import Mathlib

/-!
# Counting a group through a fibration of permutation actions (Proposition 1.3, E.11)

Let `G` act on `X` and `Y`, with an equivariant map `p : X → Y`. If on each fibre `p⁻¹(y)` the
action of the stabilizer of `y` is determined by a datum `κ_y(g)` taking at most `c` values, then
`|im (G → Sym X)| ≤ |im (G → Sym Y)| · c^{|Y|}` (`card_range_le_of_fibres`). This is the order bound
behind the embedding `G ≤ H_t ≀ ⋯ ≀ H_1` of the paper: an element acting trivially on `Y` is
determined by its actions on the fibres, each of which lies in a group of order at most `c`.
-/

namespace GaloisGroups.E2E.TowersField

open MulAction

theorem card_range_le_of_fibres {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
    [Fintype Y] (p : X → Y) (hp : ∀ (g : G) x, p (g • x) = g • p x)
    (T : Y → Type*) [∀ y, Fintype (T y)] (κ : ∀ y, G → T y) (c : ℕ)
    (hc : ∀ y, Fintype.card (T y) ≤ c)
    (hκ : ∀ y (g g' : G), g • y = y → g' • y = y → κ y g = κ y g' →
      ∀ x, p x = y → g • x = g' • x) :
    Nat.card (toPermHom G X).range ≤ Nat.card (toPermHom G Y).range * c ^ Fintype.card Y := by
  classical
  have hfinY : Finite (toPermHom G Y).range := inferInstance
  -- representatives of the elements of the image on `Y`
  let rep : (toPermHom G Y).range → G := fun π => π.2.choose
  have hrep : ∀ π, toPermHom G Y (rep π) = π := fun π => π.2.choose_spec
  let Ψ : (toPermHom G X).range → (toPermHom G Y).range × (∀ y, T y) := fun π =>
    (⟨toPermHom G Y π.2.choose, ⟨_, rfl⟩⟩,
      fun y => κ y ((rep ⟨toPermHom G Y π.2.choose, ⟨_, rfl⟩⟩)⁻¹ * π.2.choose))
  have hfix : ∀ g : G, ∀ y : Y, ((rep ⟨toPermHom G Y g, ⟨_, rfl⟩⟩)⁻¹ * g) • y = y := by
    intro g y
    have h := hrep ⟨toPermHom G Y g, ⟨_, rfl⟩⟩
    have h' : (rep ⟨toPermHom G Y g, ⟨_, rfl⟩⟩) • y = g • y :=
      congrArg (fun π : Equiv.Perm Y => π y) h
    rw [mul_smul, ← h', inv_smul_smul]
  have hinj : Function.Injective Ψ := by
    rintro ⟨π₁, h₁⟩ ⟨π₂, h₂⟩ hΨ
    simp only [Ψ, Prod.mk.injEq] at hΨ
    obtain ⟨hY, hT⟩ := hΨ
    set g₁ := h₁.choose
    set g₂ := h₂.choose
    have e₁ : toPermHom G X g₁ = π₁ := h₁.choose_spec
    have e₂ : toPermHom G X g₂ = π₂ := h₂.choose_spec
    have hY' : (⟨toPermHom G Y g₁, ⟨_, rfl⟩⟩ : (toPermHom G Y).range) =
        ⟨toPermHom G Y g₂, ⟨_, rfl⟩⟩ := hY
    apply Subtype.ext
    show π₁ = π₂
    rw [← e₁, ← e₂]
    ext x
    simp only [toPermHom_apply, toPerm_apply]
    set r := rep ⟨toPermHom G Y g₁, ⟨_, rfl⟩⟩
    have hk := congrFun hT (p x)
    rw [← hY'] at hk
    have hx := hκ (p x) (r⁻¹ * g₁) (r⁻¹ * g₂) (hfix g₁ (p x)) (by have := hfix g₂ (p x); rwa [← hY'] at this)
      hk x rfl
    rw [mul_smul, mul_smul] at hx
    exact smul_left_cancel _ hx
  calc Nat.card (toPermHom G X).range
      ≤ Nat.card ((toPermHom G Y).range × (∀ y, T y)) := Nat.card_le_card_of_injective Ψ hinj
    _ = Nat.card (toPermHom G Y).range * ∏ y, Fintype.card (T y) := by
        rw [Nat.card_prod, Nat.card_pi]
        simp only [Nat.card_eq_fintype_card]
    _ ≤ Nat.card (toPermHom G Y).range * c ^ Fintype.card Y := by
        gcongr
        exact Finset.prod_le_pow_card _ _ _ fun y _ => hc y

end GaloisGroups.E2E.TowersField
