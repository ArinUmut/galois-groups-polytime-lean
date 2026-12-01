import GaloisGroups.E2E.OuterSubs.Targets
import GaloisGroups.E2E.Geometry.RecognizeP

/-!
# The orbit partition of `t`-subsets from the orbit partition of `t`-tuples

`PreservesTupleOrbits t G a` (`Targets.lean`) says that `a` carries the `G`-orbit partition of
injective `t`-tuples to itself. It is stated for `Perm (Fin n)`; `PreservesTupleOrbits'` is the same
condition for an arbitrary type `Ω` (definitionally the same statement).

A `t`-set is the underlying set of its `t!` injective `t`-tuples, and the tuples of one set form a
union of tuple orbits, so `a` also carries the `G`-orbit partition of `t`-subsets to itself
(`orbit3_map_iff`). Consequences used by the five families:

* `cstar_map_iff`: `C_*` is preserved (`Geometry/Collinear.lean`);
* `lineRel_map_iff`: the line relation read off `C_*` is preserved (`Geometry/RecognizeP.lean`);
* `isLineIso_self`: `a` is an isomorphism of the line structure `lineRel G`;
* `ClosedUnder.image`: the image of a `G`-invariant set of tuples under `a` is `G`-invariant;
* `preservesTupleOrbits_tr`: the property is transported along a bijection `Ω ≃ Ω'`.
-/

open Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

/-- `a` preserves the `G`-orbit partition of injective `t`-tuples, for an arbitrary type `Ω`. -/
def PreservesTupleOrbits' {Ω : Type*} (t : ℕ) (G : Subgroup (Perm Ω)) (a : Perm Ω) : Prop :=
  ∀ x y : Fin t ↪ Ω,
    ((∃ π ∈ G, x.trans π.toEmbedding = y) ↔
      (∃ π ∈ G, (x.trans a.toEmbedding).trans π.toEmbedding = y.trans a.toEmbedding))

/-- The definition of `Targets.lean` is the case `Ω = Fin n`. -/
theorem preservesTupleOrbits_iff {n : ℕ} (t : ℕ) (G : Subgroup (Perm (Fin n)))
    (a : Perm (Fin n)) : PreservesTupleOrbits t G a ↔ PreservesTupleOrbits' t G a :=
  Iff.rfl

/-- A set of `t`-tuples is closed under `G`. -/
def ClosedUnder {Ω : Type*} {t : ℕ} (G : Subgroup (Perm Ω)) (Q : Set (Fin t ↪ Ω)) : Prop :=
  ∀ x ∈ Q, ∀ g ∈ G, x.trans g.toEmbedding ∈ Q

/-- The image of a set of `t`-tuples under `a`. -/
def ImageSet {Ω : Type*} {t : ℕ} (a : Perm Ω) (Q : Set (Fin t ↪ Ω)) : Set (Fin t ↪ Ω) :=
  {y | ∃ x ∈ Q, x.trans a.toEmbedding = y}

section Poly

variable {Ω : Type*}

theorem preservesTupleOrbits_symm {t : ℕ} {G : Subgroup (Perm Ω)} {a : Perm Ω}
    (h : PreservesTupleOrbits' t G a) : PreservesTupleOrbits' t G a.symm := by
  have hxa : ∀ (t' : ℕ) (x : Fin t' ↪ Ω), (x.trans a.symm.toEmbedding).trans a.toEmbedding = x := by
    intro t' x
    ext i
    simp
  intro x y
  have h1 := h (x.trans a.symm.toEmbedding) (y.trans a.symm.toEmbedding)
  rw [hxa, hxa] at h1
  exact h1.symm

theorem ClosedUnder.image {t : ℕ} {G : Subgroup (Perm Ω)} {a : Perm Ω}
    (h : PreservesTupleOrbits' t G a) {Q : Set (Fin t ↪ Ω)} (hQ : ClosedUnder G Q) :
    ClosedUnder G (ImageSet a Q) := by
  intro z hz g hg
  obtain ⟨x, hx, rfl⟩ := hz
  have hkey : (x.trans a.toEmbedding).trans g.toEmbedding =
      (x.trans (a.symm * g * a).toEmbedding).trans a.toEmbedding := by
    ext i
    simp [mul_assoc]
  have hx' : x.trans (a.symm * g * a).toEmbedding ∈ Q := by
    obtain ⟨π, hπ, hπeq⟩ := (h x (x.trans (a.symm * g * a).toEmbedding)).2 ⟨g, hg, hkey⟩
    rw [← hπeq]
    exact hQ x hx π hπ
  exact ⟨x.trans (a.symm * g * a).toEmbedding, hx', hkey.symm⟩

theorem mem_imageSet_iff {t : ℕ} {a : Perm Ω} {Q : Set (Fin t ↪ Ω)} (x : Fin t ↪ Ω) :
    x ∈ ImageSet a Q ↔ x.trans a.symm.toEmbedding ∈ Q := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h : (y.trans a.toEmbedding).trans a.symm.toEmbedding = y := by
      ext i; simp
    rw [h]
    exact hy
  · intro hx
    exact ⟨x.trans a.symm.toEmbedding, hx, by ext i; simp⟩

theorem preservesTupleOrbits_tr {t : ℕ} {G : Subgroup (Perm Ω)} {a : Perm Ω}
    (h : PreservesTupleOrbits' t G a) {Ω' : Type*} (ψ : Ω ≃ Ω') :
    PreservesTupleOrbits' t (tr ψ G) (ψ.permCongr a) := by
  have key : ∀ (x y : Fin t ↪ Ω'), (∃ π ∈ tr ψ G, x.trans π.toEmbedding = y) ↔
      (∃ g ∈ G, (x.trans ψ.symm.toEmbedding).trans g.toEmbedding = y.trans ψ.symm.toEmbedding) := by
    intro x y
    constructor
    · rintro ⟨π, hπ, hπy⟩
      obtain ⟨g, hg, hgπ⟩ := exists_of_mem_tr hπ
      refine ⟨g, hg, ?_⟩
      ext i
      have h1 : y i = π (x i) := by rw [← hπy]; rfl
      have h2 : π (x i) = ψ (g (ψ.symm (x i))) := by
        have := hgπ (ψ.symm (x i))
        simpa using this
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
      rw [h1, h2]
      simp
    · rintro ⟨g, hg, hgxy⟩
      refine ⟨ψ.permCongr g, permCongr_mem_tr hg, ?_⟩
      ext i
      have h1 : g (ψ.symm (x i)) = ψ.symm (y i) := by
        have := congrArg (fun e : Fin t ↪ Ω => e i) hgxy
        simpa only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] using this
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.permCongr_apply]
      rw [h1]
      simp
  have key2 : ∀ (x : Fin t ↪ Ω'), (x.trans ψ.symm.toEmbedding).trans a.toEmbedding =
      (x.trans (ψ.permCongr a).toEmbedding).trans ψ.symm.toEmbedding := by
    intro x
    ext i
    simp [Equiv.permCongr_apply]
  intro x y
  have h' := h (x.trans ψ.symm.toEmbedding) (y.trans ψ.symm.toEmbedding)
  rw [key x y, key (x.trans (ψ.permCongr a).toEmbedding) (y.trans (ψ.permCongr a).toEmbedding),
    ← key2 x, ← key2 y]
  exact h'

end Poly

section Small

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-! ### The set underlying an embedding -/

/-- The `t`-subset underlying an embedding `Fin t ↪ Ω`. -/
def embSet {t : ℕ} (x : Fin t ↪ Ω) : Finset Ω := Finset.univ.map x

theorem embSet_trans {t : ℕ} (x : Fin t ↪ Ω) (g : Perm Ω) :
    embSet (x.trans g.toEmbedding) = (embSet x).map g.toEmbedding := by
  simp [embSet, Finset.map_map]

theorem card_embSet {t : ℕ} (x : Fin t ↪ Ω) : (embSet x).card = t := by
  simp [embSet]

/-- Every `t`-subset is the underlying set of some embedding `Fin t ↪ Ω`. -/
theorem exists_embSet_eq {t : ℕ} (S : Finset Ω) (hS : S.card = t) :
    ∃ x : Fin t ↪ Ω, embSet x = S := by
  classical
  let e : ↥S ≃ Fin t := Finset.equivFinOfCardEq hS
  have hinj : Function.Injective fun i : Fin t => ((e.symm i : ↥S) : Ω) := fun i j h =>
    e.symm.injective (Subtype.ext h)
  refine ⟨⟨fun i => ((e.symm i : ↥S) : Ω), hinj⟩, ?_⟩
  ext a
  simp only [embSet, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact (e.symm i).2
  · intro ha
    exact ⟨e ⟨a, ha⟩, by simp⟩

/-! ### Orbits of tuples and of their underlying sets -/

/-- The `G`-orbit of an embedding. -/
def tupleOrbit {t : ℕ} (G : Subgroup (Perm Ω)) (x : Fin t ↪ Ω) : Set (Fin t ↪ Ω) :=
  {y | ∃ g ∈ G, x.trans g.toEmbedding = y}

theorem orbit3_embSet {t : ℕ} (G : Subgroup (Perm Ω)) (x : Fin t ↪ Ω) :
    orbit3 G (embSet x) = {T : Finset Ω | ∃ y ∈ tupleOrbit G x, embSet y = T} := by
  ext T
  constructor
  · rintro ⟨g, hg, hgT⟩
    exact ⟨x.trans g.toEmbedding, ⟨g, hg, rfl⟩, by rw [embSet_trans, hgT]⟩
  · rintro ⟨y, ⟨g, hg, rfl⟩, hyT⟩
    exact ⟨g, hg, by rw [← embSet_trans, hyT]⟩

/-- The image of a `t`-set orbit under `a`. -/
theorem mem_orbit3_map_of_mem {t : ℕ} {G : Subgroup (Perm Ω)} {a : Perm Ω}
    (h : PreservesTupleOrbits' t G a) {S : Finset Ω} (hS : S.card = t) {T : Finset Ω}
    (hT : T ∈ orbit3 G S) : T.map a.toEmbedding ∈ orbit3 G (S.map a.toEmbedding) := by
  obtain ⟨x, rfl⟩ := exists_embSet_eq S hS
  rw [orbit3_embSet] at hT
  rw [← embSet_trans x a, orbit3_embSet]
  obtain ⟨y, hy, hyT⟩ := hT
  exact ⟨y.trans a.toEmbedding, (h x y).1 hy, by rw [embSet_trans, hyT]⟩

theorem map_symm_map (S : Finset Ω) (a : Perm Ω) :
    (S.map a.toEmbedding).map a.symm.toEmbedding = S := by
  rw [Finset.map_map]
  have h : a.toEmbedding.trans a.symm.toEmbedding = (Equiv.refl Ω).toEmbedding := by
    ext i; simp
  rw [h]
  simp

/-- **The orbits of `t`-sets are preserved.** -/
theorem orbit3_map_iff {t : ℕ} {G : Subgroup (Perm Ω)} {a : Perm Ω}
    (h : PreservesTupleOrbits' t G a) {S : Finset Ω} (hS : S.card = t) (T : Finset Ω) :
    T ∈ orbit3 G S ↔ T.map a.toEmbedding ∈ orbit3 G (S.map a.toEmbedding) := by
  refine ⟨mem_orbit3_map_of_mem h hS, fun hT => ?_⟩
  have h' := preservesTupleOrbits_symm h
  have h2 := mem_orbit3_map_of_mem h' (S := S.map a.toEmbedding) (by rwa [Finset.card_map]) hT
  rwa [map_symm_map, map_symm_map] at h2

/-! ### The collinear orbits `C_*` and the line relation -/

theorem sNum_map {G : Subgroup (Perm Ω)} {a : Perm Ω} (h : PreservesTupleOrbits' 3 G a)
    {S : Finset Ω} (hS : S.card = 3) (x y : Ω) :
    sNum G (S.map a.toEmbedding) (a x) (a y) = sNum G S x y := by
  unfold sNum
  refine Nat.card_congr (Equiv.subtypeEquiv a.symm ?_)
  intro w
  have hmap : ({x, y, a.symm w} : Finset Ω).map a.toEmbedding = {a x, a y, w} := by
    rw [map_triple]
    simp
  rw [← hmap, orbit3_map_iff h hS]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun e => h1 ((Equiv.symm_apply_eq a).1 e), fun e => h2 ((Equiv.symm_apply_eq a).1 e), h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun e => h1 ((Equiv.symm_apply_eq a).2 e), fun e => h2 ((Equiv.symm_apply_eq a).2 e), h3⟩

theorem cstar_map_iff {G : Subgroup (Perm Ω)} {a : Perm Ω} (h : PreservesTupleOrbits' 3 G a)
    (S : Finset Ω) : S.map a.toEmbedding ∈ Cstar G ↔ S ∈ Cstar G := by
  simp only [Cstar, Set.mem_setOf_eq, Finset.card_map]
  constructor
  · rintro ⟨h3, x, hx, y, hy, hxy, hlt⟩
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_map.1 hy
    simp only [Equiv.coe_toEmbedding] at hlt
    exact ⟨h3, x₀, hx₀, y₀, hy₀, fun e => hxy (by rw [e]),
      by rwa [sNum_map h h3] at hlt⟩
  · rintro ⟨h3, x, hx, y, hy, hxy, hlt⟩
    exact ⟨h3, a x, Finset.mem_map.2 ⟨x, hx, rfl⟩, a y, Finset.mem_map.2 ⟨y, hy, rfl⟩,
      fun e => hxy (a.injective e), by rwa [sNum_map h h3]⟩

theorem lineRel_map_iff {G : Subgroup (Perm Ω)} {a : Perm Ω} (h : PreservesTupleOrbits' 3 G a)
    (x y z : Ω) : lineRel G x y z ↔ lineRel G (a x) (a y) (a z) := by
  unfold lineRel
  by_cases hzx : z = x
  · subst hzx; simp
  by_cases hzy : z = y
  · subst hzy; simp
  rw [or_iff_right hzx, or_iff_right hzy, or_iff_right (fun e => hzx (a.injective e)),
    or_iff_right (fun e => hzy (a.injective e)), ← map_triple a x y z, cstar_map_iff h]

/-- **The line relation read off `C_*` is preserved.** -/
theorem isLineIso_self {G : Subgroup (Perm Ω)} {a : Perm Ω} (h : PreservesTupleOrbits' 3 G a) :
    IsLineIso (Ω := Ω) (Ω' := Ω) (lineRel G) (lineRel G) a :=
  fun x y z _ => lineRel_map_iff h x y z

end Small

end GaloisGroups.E2E.OuterSubs
