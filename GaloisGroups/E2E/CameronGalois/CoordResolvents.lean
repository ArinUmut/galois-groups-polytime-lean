import Mathlib
import GaloisGroups.E2E.CameronGalois.Resolvents
import GaloisGroups.E2E.CameronGalois.OrbitTests

/-!
# The Galois groups of `h` and of `∏_c (X - η_c)` (Lemma 3.5, tests)

In the setting `CoordSetting` (`L/K` Galois, `ρ : Gal(L/K) ↪ S_m ≀ S_r`, `θ`, `η`), with the roots in
a field `E ⊇ L` (in the paper `E = ℂ`) labelled through bijections `en : ι ≃ [r] × [m]` and
`en' : ι' ≃ [r]`:

* `mem_galPermGroup_h`: `π ∈ Gal(h)` iff some `w ∈ G` acts on `[r] × [m]` as `π` does on the labels;
  `card_galPermGroup_h`: `|Gal(h)| = |G|` (the action on `[r] × [m]` is faithful).
* `mem_galPermGroup_eta`, `card_galPermGroup_eta`: the same for `∏_c (X - η_c)` and the top action,
  `|Gal(∏_c (X - η_c))| = |π_top(G)|`.
* `condC_iff_galois`: condition (c) of Lemma 3.5 holds iff `|Gal(∏_c (X - η_c))| < |Gal(h)|`, which
  Landau's algorithm decides with the bound `b = |Gal(∏_c (X - η_c))| ≤ r!`.
-/

namespace GaloisGroups

open Polynomial Equiv

namespace Wr

variable {m r : ℕ}

/-- `S_m ≀ S_r` as permutations of `[r] × [m]`. -/
def blockHom (m r : ℕ) : Wr m r →* Perm (Fin r × Fin m) where
  toFun w :=
    { toFun := blockAct w
      invFun := blockAct w⁻¹
      left_inv := fun p => by rw [← blockAct_mul, inv_mul_cancel, blockAct_one]
      right_inv := fun p => by rw [← blockAct_mul, mul_inv_cancel, blockAct_one] }
  map_one' := Equiv.ext blockAct_one
  map_mul' a b := Equiv.ext (blockAct_mul a b)

theorem blockHom_apply (w : Wr m r) (p : Fin r × Fin m) : blockHom m r w p = blockAct w p := rfl

theorem blockHom_injective (hm : 0 < m) : Function.Injective (blockHom m r) := fun _ _ h =>
  blockAct_injective hm fun p => congrArg (fun g : Perm (Fin r × Fin m) => g p) h

end Wr

namespace CoordSetting

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {m r : ℕ} (D : CoordSetting K L m r)
  [FiniteDimensional K L] [IsGalois K L]
  {E : Type*} [Field E] [Algebra K E] [Algebra L E] [IsScalarTower K L E]

/-- **`Gal(h)` is `G` acting on `[r] × [m]`.** -/
theorem mem_galPermGroup_h (P : K[X]) (hP : P.map (algebraMap K L) = ∏ p, (X - C (D.θ p)))
    [Fact ((P.map (algebraMap K E)).Splits)] {ι : Type*} (en : ι ≃ Fin r × Fin m)
    (ℓ : ι ≃ P.rootSet E) (hℓ : ∀ i, (ℓ i : E) = algebraMap L E (D.θ (en i))) (π : Perm ι) :
    π ∈ galPermGroup P E ℓ ↔ ∃ w ∈ D.G, ∀ i, Wr.blockAct w (en i) = en (π i) := by
  rw [mem_galPermGroup_resolvent_of_tower ((Wr.blockHom m r).comp D.ρ) D.θ D.θ_inj
    (fun σ p => D.θ_eq σ p) P hP en ℓ hℓ]
  constructor
  · rintro ⟨σ, h⟩
    exact ⟨_, ⟨σ, rfl⟩, h⟩
  · rintro ⟨_, ⟨σ, rfl⟩, h⟩
    exact ⟨σ, h⟩

theorem galPermGroup_h_eq (P : K[X]) (hP : P.map (algebraMap K L) = ∏ p, (X - C (D.θ p)))
    [Fact ((P.map (algebraMap K E)).Splits)] {ι : Type*} (en : ι ≃ Fin r × Fin m)
    (ℓ : ι ≃ P.rootSet E) (hℓ : ∀ i, (ℓ i : E) = algebraMap L E (D.θ (en i))) :
    galPermGroup P E ℓ =
      D.G.map ((permCongrHom en.symm).toMonoidHom.comp (Wr.blockHom m r)) := by
  ext π
  rw [D.mem_galPermGroup_h P hP en ℓ hℓ]
  constructor
  · rintro ⟨w, hw, h⟩
    refine ⟨w, hw, Equiv.ext fun i => ?_⟩
    simp [permCongr_apply, Wr.blockHom_apply, h]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w, hw, fun i => ?_⟩
    simp [permCongr_apply, Wr.blockHom_apply]

/-- **`|Gal(h)| = |G|`.** -/
theorem card_galPermGroup_h (hm : 0 < m) (P : K[X])
    (hP : P.map (algebraMap K L) = ∏ p, (X - C (D.θ p)))
    [Fact ((P.map (algebraMap K E)).Splits)] {ι : Type*} (en : ι ≃ Fin r × Fin m)
    (ℓ : ι ≃ P.rootSet E) (hℓ : ∀ i, (ℓ i : E) = algebraMap L E (D.θ (en i))) :
    Nat.card (galPermGroup P E ℓ) = Nat.card D.G := by
  rw [D.galPermGroup_h_eq P hP en ℓ hℓ]
  exact Subgroup.card_map_of_injective
    ((permCongrHom en.symm).injective.comp (Wr.blockHom_injective hm))

/-- **`Gal(∏_c (X - η_c))` is `G` acting on the coordinates.** -/
theorem mem_galPermGroup_eta (P : K[X]) (hP : P.map (algebraMap K L) = ∏ c, (X - C (D.η c)))
    [Fact ((P.map (algebraMap K E)).Splits)] {ι : Type*} (en : ι ≃ Fin r)
    (ℓ : ι ≃ P.rootSet E) (hℓ : ∀ i, (ℓ i : E) = algebraMap L E (D.η (en i))) (π : Perm ι) :
    π ∈ galPermGroup P E ℓ ↔ ∃ w ∈ D.G, ∀ i, w.right (en i) = en (π i) := by
  rw [mem_galPermGroup_resolvent_of_tower ((SemidirectProduct.rightHom).comp D.ρ) D.η D.η_inj
    (fun σ c => D.η_eq σ c) P hP en ℓ hℓ]
  constructor
  · rintro ⟨σ, h⟩
    exact ⟨_, ⟨σ, rfl⟩, h⟩
  · rintro ⟨_, ⟨σ, rfl⟩, h⟩
    exact ⟨σ, h⟩

/-- **`|Gal(∏_c (X - η_c))| = |π_top(G)|`.** -/
theorem card_galPermGroup_eta (P : K[X]) (hP : P.map (algebraMap K L) = ∏ c, (X - C (D.η c)))
    [Fact ((P.map (algebraMap K E)).Splits)] {ι : Type*} (en : ι ≃ Fin r)
    (ℓ : ι ≃ P.rootSet E) (hℓ : ∀ i, (ℓ i : E) = algebraMap L E (D.η (en i))) :
    Nat.card (galPermGroup P E ℓ) = Nat.card (D.G.map (SemidirectProduct.rightHom)) := by
  have h : galPermGroup P E ℓ =
      (D.G.map (SemidirectProduct.rightHom)).map (permCongrHom en.symm).toMonoidHom := by
    ext π
    rw [D.mem_galPermGroup_eta P hP en ℓ hℓ]
    constructor
    · rintro ⟨w, hw, h⟩
      refine ⟨w.right, ⟨w, hw, rfl⟩, Equiv.ext fun i => ?_⟩
      simp [permCongr_apply, h]
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨w, hw, fun i => ?_⟩
      simp [permCongr_apply]
  rw [h]
  exact Subgroup.card_map_of_injective (permCongrHom en.symm).injective

/-- **Condition (c) of Lemma 3.5 through Galois group orders.** -/
theorem condC_iff_galois (hm : 0 < m) (P : K[X])
    (hP : P.map (algebraMap K L) = ∏ p, (X - C (D.θ p)))
    [Fact ((P.map (algebraMap K E)).Splits)] {ι : Type*} (en : ι ≃ Fin r × Fin m)
    (ℓ : ι ≃ P.rootSet E) (hℓ : ∀ i, (ℓ i : E) = algebraMap L E (D.θ (en i)))
    (P' : K[X]) (hP' : P'.map (algebraMap K L) = ∏ c, (X - C (D.η c)))
    [Fact ((P'.map (algebraMap K E)).Splits)] {ι' : Type*} (en' : ι' ≃ Fin r)
    (ℓ' : ι' ≃ P'.rootSet E) (hℓ' : ∀ i, (ℓ' i : E) = algebraMap L E (D.η (en' i))) :
    CondC D.G ↔ Nat.card (galPermGroup P' E ℓ') < Nat.card (galPermGroup P E ℓ) := by
  rw [D.card_galPermGroup_h hm P hP en ℓ hℓ, D.card_galPermGroup_eta P' hP' en' ℓ' hℓ',
    Wr.condC_iff_card]

end CoordSetting

end GaloisGroups
