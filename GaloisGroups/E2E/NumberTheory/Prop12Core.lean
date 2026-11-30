import GaloisGroups.E2E.NumberTheory.Prop12Group

/-!
# Proposition 1.2: primitivity of a `G`-set with product structure

Paper reference: proof of Proposition 1.2, "Its Galois group", last paragraph. A group `G` acts on
a set `Ω` that is identified (`e`) with `Fin k → Fin 5` so that every `g` acts in product form: it
permutes the coordinates by `τ g` and the values in coordinate `l` by `s g l`.

* `ProdStructure`: the data.
* `ProdStructure.psi`: the homomorphism `G → Perm (Fin k → Fin 5)`.
* `isPreprimitive_of_prod`: if `G` is transitive on the coordinates, realizes every element of
  `A_5` in coordinate `i₀` while fixing it, and contains a nontrivial element supported on
  coordinate `i₀`, then `G` acts primitively on `Ω`.
-/

open Equiv

namespace GaloisGroups.E2E.NumberTheory

open GaloisGroups

variable {G Ω : Type*} [Group G] [MulAction G Ω] {k : ℕ}

/-- An identification of `Ω` with `Fin k → Fin 5` in which `G` acts in product form. -/
structure ProdStructure (G Ω : Type*) [Group G] [MulAction G Ω] (k : ℕ) where
  e : Ω ≃ (Fin k → Fin 5)
  τ : G → Perm (Fin k)
  s : G → Fin k → Perm (Fin 5)
  form : ∀ (g : G) (z : Ω) (l : Fin k), e (g • z) (τ g l) = s g l (e z l)

namespace ProdStructure

variable (P : ProdStructure G Ω k)

/-- The action of `g` on `Fin k → Fin 5` transported along `e`. -/
def psiFun (g : G) : Perm (Fin k → Fin 5) :=
  P.e.symm.trans ((MulAction.toPerm g).trans P.e)

theorem psiFun_apply (g : G) (w : Fin k → Fin 5) : P.psiFun g w = P.e (g • P.e.symm w) := rfl

/-- `G → Perm (Fin k → Fin 5)`. -/
def psi : G →* Perm (Fin k → Fin 5) where
  toFun := P.psiFun
  map_one' := by ext w : 1; simp [psiFun_apply]
  map_mul' g h := by
    ext w : 1
    simp [psiFun_apply, mul_smul]

theorem psi_form (g : G) (w : Fin k → Fin 5) (l : Fin k) :
    P.psi g w (P.τ g l) = P.s g l (w l) := by
  have := P.form g (P.e.symm w) l
  rwa [Equiv.apply_symm_apply] at this

theorem psi_equivariant (g : G) (z : Ω) : P.e (g • z) = P.psi g (P.e z) := by
  show P.e (g • z) = P.e (g • P.e.symm (P.e z))
  rw [Equiv.symm_apply_apply]

end ProdStructure

/-- **Primitivity of a product-structured `G`-set.** -/
theorem isPreprimitive_of_prod (P : ProdStructure G Ω k) (i₀ : Fin k)
    (htop : ∀ i j : Fin k, ∃ g : G, P.τ g i = j)
    (hcoord : ∀ a ∈ alternatingGroup (Fin 5), ∃ g : G, P.τ g i₀ = i₀ ∧ P.s g i₀ = a)
    (hinert : ∃ g : G, ∃ c : Perm (Fin 5), c ≠ 1 ∧ P.τ g = 1 ∧ P.s g i₀ = c ∧
      ∀ l, l ≠ i₀ → P.s g l = 1) :
    MulAction.IsPreprimitive G Ω := by
  classical
  have hprim : MulAction.IsPreprimitive P.psi.range (Fin k → Fin 5) := by
    refine prop12_primitive i₀ ?_ ?_ ?_
    · intro i j
      obtain ⟨g, hg⟩ := htop i j
      exact ⟨P.psi g, ⟨g, rfl⟩, P.τ g, P.s g, fun z l => P.psi_form g z l, hg⟩
    · intro a ha
      obtain ⟨g, hg1, hg2⟩ := hcoord a ha
      exact ⟨P.psi g, ⟨g, rfl⟩, P.τ g, P.s g, fun z l => P.psi_form g z l, hg1, hg2⟩
    · obtain ⟨g, c, hc, hτ, hs, hs'⟩ := hinert
      refine ⟨c, hc, ⟨g, ?_⟩⟩
      ext w l
      have := P.psi_form g w l
      rw [hτ] at this
      simp only [Perm.one_apply] at this
      rw [baseElt_apply, this]
      by_cases hl : l = i₀
      · subst hl; simp [hs]
      · simp [hs' l hl, Function.update_of_ne hl]
  let f : Ω →ₑ[P.psi.rangeRestrict] (Fin k → Fin 5) :=
    { toFun := P.e
      map_smul' := fun g z => P.psi_equivariant g z }
  exact (MulAction.isPreprimitive_congr (φ := P.psi.rangeRestrict) (f := f)
    (MonoidHom.rangeRestrict_surjective _) P.e.bijective).2 hprim

end GaloisGroups.E2E.NumberTheory