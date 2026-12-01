import GaloisGroups.E2E.OuterSubs.OrbitSets
import GaloisGroups.E2E.NumberTheoryProg.P49Spec
import GaloisGroups.E2E.Geometry.Collinear

/-!
# The residue line structure is the conjugate of the complex one

`relab ℓ ℓ'` conjugates `GalLab f ℓ` to `GalLab f ℓ'` (`galLab_relabel`). Since the line relation
`lineRel G` is read off the `G`-orbit partition of `3`-sets (`C_*`), it is conjugation equivariant:
`lineRel (σ G σ⁻¹) x y z ↔ lineRel G (σ⁻¹ x) (σ⁻¹ y) (σ⁻¹ z)` (`lineRel_conj`). Hence
`relab ℓ' ℓ` is a line isomorphism from the residue line structure to the complex one
(`isLineIso_relab`), and the conjugates of `GalLab f ℓ'` and `GalLab f ℓ` by the two coordinate maps
coincide (`tr_relab`).
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry GaloisGroups.E2E.NumberTheoryProg

/-- Conjugation of a permutation group. -/
def conjSubPerm {Ω : Type*} (σ : Perm Ω) (G : Subgroup (Perm Ω)) : Subgroup (Perm Ω) :=
  G.map (MulAut.conj σ).toMonoidHom

theorem mem_conjSubPerm {Ω : Type*} {σ : Perm Ω} {G : Subgroup (Perm Ω)} {x : Perm Ω} :
    x ∈ conjSubPerm σ G ↔ σ⁻¹ * x * σ ∈ G := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [mul_assoc] using hy
  · intro h
    exact ⟨σ⁻¹ * x * σ, h, by simp [mul_assoc]⟩

/-- The interface's `conjSub` is `conjSubPerm`. -/
theorem conjSubPerm_eq_conjSub {n : ℕ} (σ : Perm (Fin n)) (G : Subgroup (Perm (Fin n))) :
    conjSubPerm σ G = GaloisGroups.E2E.NumberTheoryProg.conjSub σ G := rfl

/-- An embedding identity: conjugating by `σ` is mapping back, acting, and mapping forward. -/
theorem trans_embedding_conj {Ω : Type*} (σ : Perm Ω) (g : Perm Ω) :
    σ.symm.toEmbedding.trans (g.toEmbedding.trans σ.toEmbedding) =
      (σ * g * σ⁻¹).toEmbedding := by
  ext x
  rfl

/-- **The `3`-set orbits are conjugation equivariant.** -/
theorem mem_orbit3_conj {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {G : Subgroup (Perm Ω)} {σ : Perm Ω} {S T : Finset Ω} :
    T ∈ orbit3 (conjSubPerm σ G) S ↔
      T.map σ.symm.toEmbedding ∈ orbit3 G (S.map σ.symm.toEmbedding) := by
  constructor
  · rintro ⟨π, hπ, hgoal⟩
    rw [conjSubPerm, Subgroup.mem_map] at hπ
    obtain ⟨g, hg, hgπ⟩ := hπ
    have hπg : π = σ * g * σ⁻¹ := by rw [← hgπ]; simp
    subst hπg
    refine ⟨g, hg, ?_⟩
    rw [← hgoal, Finset.map_map, Finset.map_map]
    congr 1
    ext x
    simp
  · rintro ⟨g, hg, hgS⟩
    have hmem : σ * g * σ⁻¹ ∈ conjSubPerm σ G := by
      rw [mem_conjSubPerm]
      have h : σ⁻¹ * (σ * g * σ⁻¹) * σ = g := by group
      rw [h]; exact hg
    refine ⟨σ * g * σ⁻¹, hmem, ?_⟩
    rw [← trans_embedding_conj σ g, ← Finset.map_map, ← Finset.map_map]
    rw [hgS]
    simpa using map_symm_map T σ.symm

/-- **`sNum` is conjugation equivariant.** -/
theorem sNum_conj {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {G : Subgroup (Perm Ω)} {σ : Perm Ω} {S : Finset Ω} (x y : Ω) :
    sNum (conjSubPerm σ G) S x y =
      sNum G (S.map σ.symm.toEmbedding) (σ.symm x) (σ.symm y) := by
  unfold sNum
  refine Nat.card_congr (Equiv.subtypeEquiv σ.symm ?_)
  intro z
  have hmap : ({x, y, z} : Finset Ω).map σ.symm.toEmbedding = {σ.symm x, σ.symm y, σ.symm z} :=
    map_triple σ.symm x y z
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun e => h1 (σ.symm.injective e), fun e => h2 (σ.symm.injective e), ?_⟩
    rw [← hmap]
    exact mem_orbit3_conj.1 h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun e => h1 (by rw [e]), fun e => h2 (by rw [e]), ?_⟩
    exact mem_orbit3_conj.2 (by rwa [hmap])

/-- **`C_*` is conjugation equivariant.** -/
theorem cstar_conj {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {G : Subgroup (Perm Ω)} {σ : Perm Ω} (S : Finset Ω) :
    S ∈ Cstar (conjSubPerm σ G) ↔ S.map σ.symm.toEmbedding ∈ Cstar G := by
  unfold Cstar
  simp only [Set.mem_ofPred_eq, Finset.card_map]
  constructor
  · rintro ⟨h3, x, hx, y, hy, hxy, hlt⟩
    refine ⟨h3, σ.symm x, Finset.mem_map.2 ⟨x, hx, rfl⟩, σ.symm y,
      Finset.mem_map.2 ⟨y, hy, rfl⟩, fun e => hxy (σ.symm.injective e), ?_⟩
    rw [← sNum_conj x y]
    exact hlt
  · rintro ⟨h3, u, hu, v, hv, huv, hlt⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hv
    refine ⟨h3, x, hx, y, hy, fun e => huv (by rw [e]), ?_⟩
    rw [sNum_conj x y]
    exact hlt

/-- **The line relation is conjugation equivariant.** -/
theorem lineRel_conj {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {G : Subgroup (Perm Ω)} {σ : Perm Ω} (x y z : Ω) :
    lineRel (conjSubPerm σ G) x y z ↔ lineRel G (σ.symm x) (σ.symm y) (σ.symm z) := by
  unfold lineRel
  by_cases hzx : z = x
  · subst hzx
    simp
  by_cases hzy : z = y
  · subst hzy
    simp
  have h1 : σ.symm z ≠ σ.symm x := fun e => hzx (σ.symm.injective e)
  have h2 : σ.symm z ≠ σ.symm y := fun e => hzy (σ.symm.injective e)
  rw [or_iff_right hzx, or_iff_right hzy, or_iff_right h1, or_iff_right h2]
  rw [← map_triple σ.symm x y z, cstar_conj]

section Labelling

variable {f : ℤ[X]}

/-- **`relab ℓ' ℓ` carries the residue line structure to the complex one.** -/
theorem isLineIso_relab (ℓ ℓ' : Labelling f) :
    IsLineIso (lineRel (GalLab f ℓ')) (lineRel (GalLab f ℓ)) (relab ℓ' ℓ) := by
  intro x y z _
  have hσ : GalLab f ℓ' = conjSubPerm (relab ℓ ℓ') (GalLab f ℓ) := by
    rw [conjSubPerm_eq_conjSub]
    exact galLab_eq_conjSub ℓ ℓ'
  rw [hσ]
  have hs : (relab ℓ ℓ').symm = relab ℓ' ℓ := rfl
  rw [← hs]
  exact lineRel_conj x y z

/-- **The residue and complex groups coincide in the coordinates `(relab ℓ' ℓ).trans ι` and
`ι`.** -/
theorem tr_relab (ℓ ℓ' : Labelling f) {Ω : Type*} (ι : Fin f.natDegree ≃ Ω) :
    tr ((relab ℓ' ℓ).trans ι) (GalLab f ℓ') = tr ι (GalLab f ℓ) := by
  rw [← tr_trans (relab ℓ' ℓ) ι (GalLab f ℓ')]
  congr 1
  ext g
  rw [mem_tr]
  have hσ : GalLab f ℓ' = conjSubPerm (relab ℓ ℓ') (GalLab f ℓ) := by
    rw [conjSubPerm_eq_conjSub]
    exact galLab_eq_conjSub ℓ ℓ'
  rw [hσ, mem_conjSubPerm]
  have hsym : (relab ℓ' ℓ).symm = relab ℓ ℓ' := rfl
  rw [hsym]
  have hpc : (relab ℓ ℓ').permCongr g = MulAut.conj (relab ℓ ℓ') g := rfl
  rw [hpc]
  have hg : (relab ℓ ℓ')⁻¹ * MulAut.conj (relab ℓ ℓ') g * relab ℓ ℓ' = g := by
    simp [mul_assoc]
  rw [hg]

end Labelling

end GaloisGroups.E2E.OuterSubs
