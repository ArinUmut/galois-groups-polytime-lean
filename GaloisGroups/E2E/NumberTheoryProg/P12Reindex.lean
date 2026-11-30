import GaloisGroups.E2E.NumberTheory.Prop12Abstract

/-!
# Reindexing product-form data

The coordinates of `Ctx.blocks` are indexed by an arbitrary enumeration of the embeddings and of the
roots of each conjugate; the program indexes coordinates by the labels of `h` and the roots inside
a coordinate by their order among the labels of `N`. `Blocks.reindex B κ π` renames coordinates
along `κ : Fin k ≃ Fin k'` and the roots of coordinate `a` along `π a`, so that
`(B.reindex κ π).ξ (κ a) (π a j) = B.ξ a j` (`reindex_ξ`), and carries the three hypotheses of
`Blocks.isPreprimitive` over (`reindex_htop`, `reindex_hcoord`, `reindex_hinert`).
-/

open Equiv

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E.NumberTheory

namespace Blocks'

variable {G L : Type*} [Group G] [Field L] [MulSemiringAction G L] {k k' : ℕ}
  (B : Blocks G L k) (κ : Fin k ≃ Fin k') (π : Fin k → Perm (Fin 5))

/-- The reindexed data. -/
def reindex : Blocks G L k' where
  ξ i j := B.ξ (κ.symm i) ((π (κ.symm i)).symm j)
  inj := by
    intro i j i' j' h
    obtain ⟨h1, h2⟩ := B.inj _ _ _ _ h
    have hi : i = i' := κ.symm.injective h1
    subst hi
    exact ⟨rfl, (π (κ.symm i)).symm.injective h2⟩
  τ g := κ.symm.trans ((B.τ g).trans κ)
  s g i := π (B.τ g (κ.symm i)) * B.s g (κ.symm i) * (π (κ.symm i))⁻¹
  act := by
    intro g i j
    rw [B.act]
    simp [Perm.mul_apply, Perm.inv_def]

theorem reindex_ξ (a : Fin k) (j : Fin 5) : (reindex B κ π).ξ (κ a) (π a j) = B.ξ a j := by
  simp [reindex]

theorem reindex_τ (g : G) (a : Fin k) : (reindex B κ π).τ g (κ a) = κ (B.τ g a) := by
  simp [reindex]

theorem reindex_s (g : G) (a : Fin k) :
    (reindex B κ π).s g (κ a) = π (B.τ g a) * B.s g a * (π a)⁻¹ := by
  simp [reindex]

theorem reindex_htop (htop : ∀ i j : Fin k, ∃ g : G, B.τ g i = j) :
    ∀ i j : Fin k', ∃ g : G, (reindex B κ π).τ g i = j := by
  intro i j
  obtain ⟨g, hg⟩ := htop (κ.symm i) (κ.symm j)
  refine ⟨g, ?_⟩
  simp [reindex, hg]

theorem reindex_hcoord (i₀ : Fin k)
    (hcoord : ∀ a : Perm (Fin 5), ∃ g : G, B.τ g i₀ = i₀ ∧ B.s g i₀ = a) :
    ∀ a : Perm (Fin 5), ∃ g : G, (reindex B κ π).τ g (κ i₀) = κ i₀ ∧
      (reindex B κ π).s g (κ i₀) = a := by
  intro a
  obtain ⟨g, hg1, hg2⟩ := hcoord ((π i₀)⁻¹ * a * π i₀)
  refine ⟨g, by rw [reindex_τ, hg1], ?_⟩
  rw [reindex_s, hg1, hg2]
  group

theorem reindex_hinert (i₀ : Fin k)
    (hinert : ∃ g : G, ∃ c : Perm (Fin 5), c ≠ 1 ∧ B.τ g = 1 ∧ B.s g i₀ = c ∧
      ∀ l, l ≠ i₀ → B.s g l = 1) :
    ∃ g : G, ∃ c : Perm (Fin 5), c ≠ 1 ∧ (reindex B κ π).τ g = 1 ∧
      (reindex B κ π).s g (κ i₀) = c ∧ ∀ l, l ≠ κ i₀ → (reindex B κ π).s g l = 1 := by
  obtain ⟨g, c, hc, hτ, hs, hl⟩ := hinert
  refine ⟨g, π i₀ * c * (π i₀)⁻¹, ?_, ?_, ?_, ?_⟩
  · intro h
    apply hc
    have := congrArg (fun x => (π i₀)⁻¹ * x * π i₀) h
    simpa [mul_assoc] using this
  · ext i; simp [reindex, hτ]
  · rw [reindex_s, hτ, hs]; rfl
  · intro l hl'
    obtain ⟨a, rfl⟩ := κ.surjective l
    have ha : a ≠ i₀ := fun h => hl' (by rw [h])
    rw [reindex_s, hτ, hl a ha]
    simp

end Blocks'

end GaloisGroups.E2E.NumberTheoryProg
