import GaloisGroups.E2E.Interface.Literature

/-!
# Transport of permutation groups and the families of Proposition 4.5

* `tr ι G`: the group `G ≤ Sym(Ω)` carried along a bijection `ι : Ω ≃ Ω'`; `mem_tr`, `tr_trans`,
  `tr_mono`, `card_tr`.
* `isMultiplyPretransitive_iff'`: `k`-transitivity of a subgroup of `Perm Ω` in terms of its
  elements; `isMultiplyPretransitive_tr` (invariance under `tr`), `isMultiplyPretransitive_mono`,
  `three_pretransitive_of`, `isMultiplyPretransitive_of_giant`.
* `ASp B`, `AGammaSp B`: the affine groups `V ⋊ Sp(V, B)` and `V ⋊ ΓSp(V, B)`.
* `card_affineImage_le`: `|V ⋊ S| ≤ |V| · |S|`.
* The families (P), (L), (Y), (Q) of Proposition 4.5 (`FamP`, `FamL`, `FamY`, `FamQ`), over an
  arbitrary finite field `K` (the literature states them over `GaloisField p e`).
-/

namespace GaloisGroups.E2E.Geometry

open Equiv MulAction GaloisGroups GaloisGroups.E2E

open scoped LinearAlgebra.Projectivization

/-! ### Transport along a bijection -/

section Transport

variable {Ω Ω' Ω'' : Type*}

/-- The group `G` carried along `ι`: `ι G ι⁻¹`. -/
def tr (ι : Ω ≃ Ω') (G : Subgroup (Perm Ω)) : Subgroup (Perm Ω') :=
  G.map (permCongrHom ι).toMonoidHom

theorem mem_tr {ι : Ω ≃ Ω'} {G : Subgroup (Perm Ω)} {π : Perm Ω'} :
    π ∈ tr ι G ↔ ι.symm.permCongr π ∈ G := by
  unfold tr
  rw [Subgroup.mem_map_equiv]
  rfl

theorem permCongr_mem_tr {ι : Ω ≃ Ω'} {G : Subgroup (Perm Ω)} {g : Perm Ω} (hg : g ∈ G) :
    ι.permCongr g ∈ tr ι G := by
  rw [mem_tr]
  convert hg using 1
  ext x
  simp

theorem exists_of_mem_tr {ι : Ω ≃ Ω'} {G : Subgroup (Perm Ω)} {π : Perm Ω'} (h : π ∈ tr ι G) :
    ∃ g ∈ G, ∀ x, π (ι x) = ι (g x) := by
  refine ⟨_, mem_tr.1 h, fun x => ?_⟩
  simp

theorem tr_mono {ι : Ω ≃ Ω'} {G H : Subgroup (Perm Ω)} (h : G ≤ H) : tr ι G ≤ tr ι H :=
  Subgroup.map_mono h

theorem tr_trans (ι : Ω ≃ Ω') (ι' : Ω' ≃ Ω'') (G : Subgroup (Perm Ω)) :
    tr ι' (tr ι G) = tr (ι.trans ι') G := by
  ext π
  simp only [mem_tr]
  constructor <;> intro h <;> convert h using 1 <;> ext x <;> simp

theorem tr_symm_tr (ι : Ω ≃ Ω') (G : Subgroup (Perm Ω)) : tr ι.symm (tr ι G) = G := by
  rw [tr_trans]
  ext π
  rw [mem_tr]
  constructor <;> intro h <;> convert h using 1 <;> ext x <;> simp

theorem tr_tr_symm (ι : Ω ≃ Ω') (H : Subgroup (Perm Ω')) : tr ι (tr ι.symm H) = H := by
  have := tr_symm_tr ι.symm H
  rwa [Equiv.symm_symm] at this

theorem tr_refl (G : Subgroup (Perm Ω)) : tr (Equiv.refl Ω) G = G := by
  ext π
  rw [mem_tr]
  constructor <;> intro h <;> convert h using 1 <;> ext x <;> rfl

theorem tr_eq_iff {ι : Ω ≃ Ω'} {G : Subgroup (Perm Ω)} {H : Subgroup (Perm Ω')} :
    tr ι G = H ↔ G = tr ι.symm H := by
  constructor
  · rintro rfl
    exact (tr_symm_tr ι G).symm
  · rintro rfl
    have := tr_symm_tr ι.symm H
    rwa [Equiv.symm_symm] at this

theorem tr_le_iff {ι : Ω ≃ Ω'} {G : Subgroup (Perm Ω)} {H : Subgroup (Perm Ω')} :
    tr ι G ≤ H ↔ G ≤ tr ι.symm H := by
  constructor
  · intro h
    have := tr_mono (ι := ι.symm) h
    rwa [tr_symm_tr] at this
  · intro h
    have := tr_mono (ι := ι) h
    rwa [tr_tr_symm] at this

theorem le_tr_iff {ι : Ω ≃ Ω'} {G : Subgroup (Perm Ω)} {H : Subgroup (Perm Ω')} :
    H ≤ tr ι G ↔ tr ι.symm H ≤ G := by
  constructor
  · intro h
    have := tr_mono (ι := ι.symm) h
    rwa [tr_symm_tr] at this
  · intro h
    have := tr_mono (ι := ι) h
    rwa [tr_tr_symm] at this

theorem card_tr (ι : Ω ≃ Ω') (G : Subgroup (Perm Ω)) : Nat.card (tr ι G) = Nat.card G :=
  (Nat.card_congr (G.equivMapOfInjective _ (permCongrHom ι).injective).toEquiv).symm

end Transport

/-! ### Multiple transitivity of subgroups of `Perm Ω` -/

section Multiple

variable {Ω Ω' : Type*}

theorem isMultiplyPretransitive_iff' {G : Subgroup (Perm Ω)} {k : ℕ} :
    IsMultiplyPretransitive G Ω k ↔ ∀ x y : Fin k ↪ Ω, ∃ g ∈ G, ∀ i, g (x i) = y i := by
  rw [isMultiplyPretransitive_iff]
  constructor
  · intro h x y
    obtain ⟨g, hg⟩ := h x y
    exact ⟨g, g.2, fun i => congrArg (fun e : Fin k ↪ Ω => e i) hg⟩
  · intro h x y
    obtain ⟨g, hg, hxy⟩ := h x y
    exact ⟨⟨g, hg⟩, Function.Embedding.ext fun i => hxy i⟩

theorem isMultiplyPretransitive_mono {G H : Subgroup (Perm Ω)} (hGH : G ≤ H) {k : ℕ}
    (hG : IsMultiplyPretransitive G Ω k) : IsMultiplyPretransitive H Ω k := by
  rw [isMultiplyPretransitive_iff'] at hG ⊢
  intro x y
  obtain ⟨g, hg, h⟩ := hG x y
  exact ⟨g, hGH hg, h⟩

theorem isMultiplyPretransitive_tr (ι : Ω ≃ Ω') {G : Subgroup (Perm Ω)} {k : ℕ}
    (hG : IsMultiplyPretransitive G Ω k) : IsMultiplyPretransitive (tr ι G) Ω' k := by
  rw [isMultiplyPretransitive_iff'] at hG ⊢
  intro x y
  obtain ⟨g, hg, h⟩ := hG (x.trans ι.symm.toEmbedding) (y.trans ι.symm.toEmbedding)
  refine ⟨ι.permCongr g, permCongr_mem_tr hg, fun i => ?_⟩
  have := h i
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at this
  rw [Equiv.permCongr_apply, this, Equiv.apply_symm_apply]

theorem isMultiplyPretransitive_tr_iff (ι : Ω ≃ Ω') {G : Subgroup (Perm Ω)} {k : ℕ} :
    IsMultiplyPretransitive (tr ι G) Ω' k ↔ IsMultiplyPretransitive G Ω k := by
  refine ⟨fun h => ?_, isMultiplyPretransitive_tr ι⟩
  have := isMultiplyPretransitive_tr ι.symm h
  rwa [tr_symm_tr] at this

/-- `3`-transitivity from the transitivity on triples of distinct points. -/
theorem three_pretransitive_of {G : Subgroup (Perm Ω)}
    (h : ∀ x₁ x₂ x₃ y₁ y₂ y₃ : Ω, x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ → y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
      ∃ g ∈ G, g x₁ = y₁ ∧ g x₂ = y₂ ∧ g x₃ = y₃) :
    IsMultiplyPretransitive G Ω 3 := by
  rw [isMultiplyPretransitive_iff']
  intro x y
  have hx : ∀ i j : Fin 3, i ≠ j → x i ≠ x j := fun i j hij h => hij (x.injective h)
  have hy : ∀ i j : Fin 3, i ≠ j → y i ≠ y j := fun i j hij h => hij (y.injective h)
  obtain ⟨g, hg, h0, h1, h2⟩ := h (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) (hx 0 1 (by decide))
    (hx 0 2 (by decide)) (hx 1 2 (by decide)) (hy 0 1 (by decide)) (hy 0 2 (by decide))
    (hy 1 2 (by decide))
  refine ⟨g, hg, fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The points of a `3`-transitive group: transitivity on triples of distinct points. -/
theorem three_trans_apply {G : Subgroup (Perm Ω)} (hG : IsMultiplyPretransitive G Ω 3)
    {x₁ x₂ x₃ y₁ y₂ y₃ : Ω} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) (k12 : y₁ ≠ y₂)
    (k13 : y₁ ≠ y₃) (k23 : y₂ ≠ y₃) : ∃ g ∈ G, g x₁ = y₁ ∧ g x₂ = y₂ ∧ g x₃ = y₃ := by
  rw [isMultiplyPretransitive_iff'] at hG
  have inj : ∀ {a b c : Ω}, a ≠ b → a ≠ c → b ≠ c → Function.Injective ![a, b, c] := by
    intro a b c hab hac hbc i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  obtain ⟨g, hg, h⟩ := hG ⟨_, inj h12 h13 h23⟩ ⟨_, inj k12 k13 k23⟩
  exact ⟨g, hg, h 0, h 1, h 2⟩

/-- The points of a `2`-transitive group: transitivity on pairs of distinct points. -/
theorem two_trans_apply {G : Subgroup (Perm Ω)} (hG : IsMultiplyPretransitive G Ω 2)
    {x₁ x₂ y₁ y₂ : Ω} (h12 : x₁ ≠ x₂) (k12 : y₁ ≠ y₂) : ∃ g ∈ G, g x₁ = y₁ ∧ g x₂ = y₂ := by
  rw [isMultiplyPretransitive_iff'] at hG
  have inj : ∀ {a b : Ω}, a ≠ b → Function.Injective ![a, b] := by
    intro a b hab i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  obtain ⟨g, hg, h⟩ := hG ⟨_, inj h12⟩ ⟨_, inj k12⟩
  exact ⟨g, hg, h 0, h 1⟩

/-- A group containing `A_Ω` is `3`-transitive once `|Ω| ≥ 5`. -/
theorem isMultiplyPretransitive_of_giant [Fintype Ω] [DecidableEq Ω] {G : Subgroup (Perm Ω)}
    (hG : IsGiant G) (hn : 5 ≤ Fintype.card Ω) : IsMultiplyPretransitive G Ω 3 := by
  have hA : IsMultiplyPretransitive (alternatingGroup Ω) Ω 3 := by
    have h := alternatingGroup.isMultiplyPretransitive Ω
    have hle : 3 ≤ Nat.card Ω - 2 := by rw [Nat.card_eq_fintype_card]; omega
    exact @isMultiplyPretransitive_of_le _ _ _ _ 3 _ h hle (Nat.sub_le _ _) _
  exact isMultiplyPretransitive_mono hG hA

end Multiple

/-! ### Affine groups -/

section Affine

variable {V : Type*} [AddCommGroup V]

theorem affineImage_mono {S T : Subgroup (Perm V)} (hS : ∀ g ∈ S, ∀ x y, g (x + y) = g x + g y)
    (hT : ∀ g ∈ T, ∀ x y, g (x + y) = g x + g y) (h : S ≤ T) :
    affineImage S hS ≤ affineImage T hT := by
  rintro π ⟨g, hg, b, hb⟩
  exact ⟨g, h hg, b, hb⟩

theorem addRight_mem_affineImage (S : Subgroup (Perm V))
    (hS : ∀ g ∈ S, ∀ x y, g (x + y) = g x + g y) (b : V) :
    Equiv.addRight b ∈ affineImage S hS :=
  ⟨1, S.one_mem, b, fun _ => rfl⟩

theorem mem_affineImage_of_mem (S : Subgroup (Perm V))
    (hS : ∀ g ∈ S, ∀ x y, g (x + y) = g x + g y) {g : Perm V} (hg : g ∈ S) :
    g ∈ affineImage S hS :=
  ⟨g, hg, 0, fun x => (add_zero _).symm⟩

/-- An element of `V ⋊ S` that fixes `0` lies in `S`, provided the elements of `S` fix `0`. -/
theorem mem_of_mem_affineImage (S : Subgroup (Perm V))
    (hS : ∀ g ∈ S, ∀ x y, g (x + y) = g x + g y) {π : Perm V} (hπ : π ∈ affineImage S hS)
    (h0 : π 0 = 0) : π ∈ S := by
  obtain ⟨g, hg, b, hb⟩ := hπ
  have hg0 : g 0 = 0 := by
    have := hS g hg 0 0
    rw [add_zero] at this
    exact add_eq_left.1 this.symm
  have hb0 : b = 0 := by rw [← h0, hb, hg0, zero_add]
  convert hg using 1
  ext x
  rw [hb, hb0, add_zero]

theorem card_affineImage_le [Finite V] (S : Subgroup (Perm V))
    (hS : ∀ g ∈ S, ∀ x y, g (x + y) = g x + g y) :
    Nat.card (affineImage S hS) ≤ Nat.card V * Nat.card S := by
  rw [← Nat.card_prod]
  have : Finite S := inferInstance
  refine Nat.card_le_card_of_surjective
    (fun p : V × S => (⟨Equiv.addRight p.1 * p.2.1,
      (affineImage S hS).mul_mem (addRight_mem_affineImage S hS p.1)
        (mem_affineImage_of_mem S hS p.2.2)⟩ : affineImage S hS)) ?_
  rintro ⟨π, g, hg, b, hb⟩
  refine ⟨(b, ⟨g, hg⟩), Subtype.ext ?_⟩
  ext x
  simp [hb]

/-- A group of permutations of `V` that contains all translations is `V ⋊ G₀`, with `G₀` the
stabilizer of `0`, provided the elements fixing `0` are additive. -/
def stab0 (H : Subgroup (Perm V)) : Subgroup (Perm V) where
  carrier := {g | g ∈ H ∧ g 0 = 0}
  one_mem' := ⟨H.one_mem, rfl⟩
  mul_mem' := by
    rintro a b ⟨ha, ha0⟩ ⟨hb, hb0⟩
    exact ⟨H.mul_mem ha hb, by rw [Perm.mul_apply, hb0, ha0]⟩
  inv_mem' := by
    rintro a ⟨ha, ha0⟩
    refine ⟨H.inv_mem ha, ?_⟩
    rw [Perm.inv_eq_iff_eq, ha0]

theorem stab0_le (H : Subgroup (Perm V)) : stab0 H ≤ H := fun _ h => h.1

theorem eq_affineImage_stab0 (H : Subgroup (Perm V)) (htr : ∀ b, Equiv.addRight b ∈ H)
    (hadd : ∀ g ∈ stab0 H, ∀ x y, g (x + y) = g x + g y) :
    H = affineImage (stab0 H) hadd := by
  ext π
  constructor
  · intro hπ
    refine ⟨Equiv.addRight (-(π 0)) * π, ⟨H.mul_mem (htr _) hπ, by simp⟩, π 0, fun x => ?_⟩
    simp
  · rintro ⟨g, ⟨hg, -⟩, b, hb⟩
    have : π = Equiv.addRight b * g := by ext x; simp [hb]
    rw [this]
    exact H.mul_mem (htr b) hg

variable (K : Type*) [Field K] [Module K V]

theorem Sp_add (B : LinearMap.BilinForm K V) {g : Perm V} (hg : g ∈ Sp K V B) (x y : V) :
    g (x + y) = g x + g y :=
  GammaL_add K V (GLV_le_GammaL K V (Sp_le_GLV K V B hg)) x y

theorem GammaSp_add (B : LinearMap.BilinForm K V) {g : Perm V} (hg : g ∈ GammaSp K V B) (x y : V) :
    g (x + y) = g x + g y := by
  obtain ⟨σ, c, -, ha, -⟩ := hg
  exact ha x y

/-- `V ⋊ Sp(V, B)`. -/
def ASp (B : LinearMap.BilinForm K V) : Subgroup (Perm V) :=
  affineImage (Sp K V B) fun _ hg => Sp_add K B hg

/-- `V ⋊ ΓSp(V, B)`, the semilinear similitudes extended by the translations. -/
def AGammaSp (B : LinearMap.BilinForm K V) : Subgroup (Perm V) :=
  affineImage (GammaSp K V B) fun _ hg => GammaSp_add K B hg

theorem Sp_le_GammaSp (B : LinearMap.BilinForm K V) : Sp K V B ≤ GammaSp K V B := by
  rintro g ⟨L, hL, rfl⟩
  exact ⟨RingEquiv.refl K, 1, one_ne_zero, fun x y => L.map_add x y, fun a x => L.map_smul a x,
    fun _ _ => by simp only [linearToPerm]; erw [hL _ _]; simp⟩

theorem GammaSp_le_GammaL (B : LinearMap.BilinForm K V) : GammaSp K V B ≤ GammaL K V := by
  rintro g ⟨σ, c, -, ha, hs, -⟩
  exact ⟨σ, ha, hs⟩

end Affine

/-! ### The families of Proposition 4.5 -/

section Families

variable {Ω : Type*} (G : Subgroup (Perm Ω))

/-- Family (P): `PSL_d(K) ≤ G ≤ PΓL_d(K)` on the points of `PG(d-1, K)`, `d ≥ 3`. -/
def FamP (K : Type) [Field K] (d : ℕ) : Prop :=
  3 ≤ d ∧ ∃ ι : Ω ≃ ℙ K (Fin d → K),
    PSL K (Fin d → K) ≤ tr ι G ∧ tr ι G ≤ PGammaL K (Fin d → K)

/-- Family (L): `V ⋊ G₀` with `V = K^a`, `|K| ≥ 3`, `a ≥ 3`, `SL_a(K) ≤ G₀ ≤ ΓL_a(K)` (so
`SL_a(K) ⊴ G₀`), i.e. `ASL_a(K) ≤ G ≤ AΓL_a(K)`. -/
def FamL (K : Type) [Field K] (a : ℕ) : Prop :=
  3 ≤ a ∧ 3 ≤ Nat.card K ∧ ∃ ι : Ω ≃ (Fin a → K),
    ASL K (Fin a → K) ≤ tr ι G ∧ tr ι G ≤ AGammaL K (Fin a → K)

/-- Family (Y): `V ⋊ G₀` with `V = K^m`, `m = 2a ≥ 4`, and `Sp(V, B) ≤ G₀ ≤ ΓSp(V, B)` for a
nondegenerate alternating form `B`. -/
def FamY (K : Type) [Field K] (m : ℕ) : Prop :=
  4 ≤ m ∧ Even m ∧ ∃ B : LinearMap.BilinForm K (Fin m → K), B.IsAlt ∧ B.Nondegenerate ∧
    ∃ ι : Ω ≃ (Fin m → K), ASp K B ≤ tr ι G ∧ tr ι G ≤ AGammaSp K B

/-- Family (Q): `Sp_{2d}(2)` on `Ω^ε`, `d ≥ 3`. -/
def FamQ (d : ℕ) (ε : ℤ) : Prop :=
  3 ≤ d ∧ (ε = 1 ∨ ε = -1) ∧ ∃ ι : Ω ≃ OmegaEps (stdSympF2 d) d ε, tr ι G = Sp2dOmega d ε

end Families

end GaloisGroups.E2E.Geometry
