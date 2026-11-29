import GaloisGroups.ShaCyc

/-!
# `Ш_cyc(G)` for an arbitrary group (Section 6.4)

For a group `G` and trivial coefficients `𝔽₂`, a 2-cocycle is `f : G × G → 𝔽₂` with
`f (g h, j) + f (g, h) = f (h, j) + f (g, h j)`, and `f` is a coboundary on a subgroup `H` if
`f (g, h) = x h - x (g h) + x g` for some `x` and all `g, h ∈ H`. The class of `f` lies in
`Ш_cyc(G) = ker (H²(G, 𝔽₂) → ∏_{C ≤ G cyclic} H²(C, 𝔽₂))` iff `f` is a coboundary on every
cyclic subgroup `⟨g⟩`.

* `IsCocycleT`, `IsCoboundaryOnT`, `IsCoboundaryT`, `ShaCycZero G` (`Ш_cyc(G) = 0`),
  `ShaCycTop G` (`Ш_cyc(G) = H²(G, 𝔽₂)`).
* `isCocycleT_iff_mem_cocycles₂`, `isCoboundaryT_iff_mem_coboundaries₂`,
  `H2π_eq_zero_iff_isCoboundaryT`: agreement with Mathlib's `groupCohomology.H2` of the trivial
  representation.
* `shaCycZero_multiplicative_iff`: for `G = Multiplicative V` with `V` abelian, `ShaCycZero` is the
  repository's `ShaCycVanishes V 𝔽₂`.
* `pullback`: precomposition with a homomorphism; cocycles and coboundaries pull back to cocycles and
  coboundaries, and a cocycle that is a coboundary on `⟨φ e⟩` pulls back to one that is a coboundary
  on `⟨e⟩`.
* `shaCycZero_of_elementary`: `Ш_cyc(E) = 0` for every elementary abelian `2`-group `E` written
  multiplicatively (from `shaCycVanishes_of_elementary`).
-/

namespace GaloisGroups

section Defs

variable {G : Type*} [Group G]

/-- The 2-cocycle condition, trivial action on `𝔽₂`. -/
def IsCocycleT (f : G × G → ZMod 2) : Prop :=
  ∀ g h j : G, f (g * h, j) + f (g, h) = f (h, j) + f (g, h * j)

/-- `f` is a coboundary on the subgroup `H`. -/
def IsCoboundaryOnT (H : Subgroup G) (f : G × G → ZMod 2) : Prop :=
  ∃ x : G → ZMod 2, ∀ g ∈ H, ∀ h ∈ H, f (g, h) = x h - x (g * h) + x g

/-- `f` is a coboundary. -/
def IsCoboundaryT (f : G × G → ZMod 2) : Prop :=
  ∃ x : G → ZMod 2, ∀ g h : G, f (g, h) = x h - x (g * h) + x g

variable (G) in
/-- `Ш_cyc(G, 𝔽₂) = 0`: a 2-cocycle that is a coboundary on every cyclic subgroup is a coboundary. -/
def ShaCycZero : Prop :=
  ∀ f : G × G → ZMod 2, IsCocycleT f → (∀ g : G, IsCoboundaryOnT (Subgroup.zpowers g) f) →
    IsCoboundaryT f

variable (G) in
/-- `Ш_cyc(G, 𝔽₂) = H²(G, 𝔽₂)`: every 2-cocycle is a coboundary on every cyclic subgroup. -/
def ShaCycTop : Prop :=
  ∀ f : G × G → ZMod 2, IsCocycleT f → ∀ g : G, IsCoboundaryOnT (Subgroup.zpowers g) f

theorem IsCoboundaryT.isCoboundaryOnT {f : G × G → ZMod 2} (hf : IsCoboundaryT f)
    (H : Subgroup G) : IsCoboundaryOnT H f := by
  obtain ⟨x, hx⟩ := hf
  exact ⟨x, fun g _ h _ => hx g h⟩

theorem isCoboundaryT_iff_on_top {f : G × G → ZMod 2} : IsCoboundaryT f ↔ IsCoboundaryOnT ⊤ f :=
  ⟨fun h => h.isCoboundaryOnT ⊤, fun ⟨x, hx⟩ => ⟨x, fun g h => hx g trivial h trivial⟩⟩

end Defs

/-! ### Mathlib's `H²` -/

section MathlibBridge

open groupCohomology

variable {G : Type} [Group G]

theorem isCocycleT_iff_mem_cocycles₂ (f : G × G → ZMod 2) :
    f ∈ cocycles₂ (Rep.trivial (ZMod 2) G (ZMod 2)) ↔ IsCocycleT f := by
  rw [mem_cocycles₂_iff]
  rfl

theorem isCoboundaryT_iff_mem_coboundaries₂ (f : G × G → ZMod 2) :
    f ∈ coboundaries₂ (Rep.trivial (ZMod 2) G (ZMod 2)) ↔ IsCoboundaryT f := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, fun g h => ?_⟩
    have := congrFun hx (g, h)
    exact this.symm
  · rintro ⟨x, hx⟩
    exact ⟨x, funext fun q => (hx q.1 q.2).symm⟩

/-- For a cocycle `f`, its class in Mathlib's `H²(G, 𝔽₂)` vanishes iff `f` is a coboundary. -/
theorem H2π_eq_zero_iff_isCoboundaryT (f : G × G → ZMod 2) (hf : IsCocycleT f) :
    H2π (Rep.trivial (ZMod 2) G (ZMod 2)) ⟨f, (isCocycleT_iff_mem_cocycles₂ f).mpr hf⟩ = 0 ↔
      IsCoboundaryT f := by
  rw [H2π_eq_zero_iff]
  exact isCoboundaryT_iff_mem_coboundaries₂ f

end MathlibBridge

/-! ### Agreement with the abelian definitions of `ShaCyc.lean` -/

section Abelian

variable {V : Type*} [AddCommGroup V]

/-- The multiplicative cochain on `Multiplicative V` attached to an additive one. -/
def toMulCochainT (f : V × V → ZMod 2) : Multiplicative V × Multiplicative V → ZMod 2 :=
  fun q => f (q.1.toAdd, q.2.toAdd)

/-- The additive cochain attached to a cochain on `Multiplicative V`. -/
def toAddCochainT (f : Multiplicative V × Multiplicative V → ZMod 2) : V × V → ZMod 2 :=
  fun q => f (Multiplicative.ofAdd q.1, Multiplicative.ofAdd q.2)

theorem isCocycleT_iff_isCocycle2 (f : Multiplicative V × Multiplicative V → ZMod 2) :
    IsCocycleT f ↔ IsCocycle2 (toAddCochainT f) :=
  ⟨fun h u v w => h (.ofAdd u) (.ofAdd v) (.ofAdd w), fun h g g' g'' => h g.toAdd g'.toAdd g''.toAdd⟩

theorem isCoboundaryT_iff_isCoboundary2 (f : Multiplicative V × Multiplicative V → ZMod 2) :
    IsCoboundaryT f ↔ IsCoboundary2 (toAddCochainT f) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun v => x (.ofAdd v), fun u v => hx (.ofAdd u) (.ofAdd v)⟩
  · rintro ⟨x, hx⟩
    exact ⟨fun g => x g.toAdd, fun g h => hx g.toAdd h.toAdd⟩

theorem isCoboundaryOnT_zpowers_iff (f : Multiplicative V × Multiplicative V → ZMod 2) (v : V) :
    IsCoboundaryOnT (Subgroup.zpowers (Multiplicative.ofAdd v)) f ↔
      IsCoboundaryOn (AddSubgroup.zmultiples v) (toAddCochainT f) := by
  have hmem : ∀ u : V, Multiplicative.ofAdd u ∈ Subgroup.zpowers (Multiplicative.ofAdd v) ↔
      u ∈ AddSubgroup.zmultiples v := by
    intro u
    rw [Subgroup.mem_zpowers_iff, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by simpa [← ofAdd_zsmul] using hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [← ofAdd_zsmul, hk]⟩
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun u => x (.ofAdd u), fun u hu w hw => hx _ ((hmem u).mpr hu) _ ((hmem w).mpr hw)⟩
  · rintro ⟨x, hx⟩
    refine ⟨fun g => x g.toAdd, fun g hg h hh => ?_⟩
    exact hx g.toAdd ((hmem g.toAdd).mp hg) h.toAdd ((hmem h.toAdd).mp hh)

/-- For abelian `V`, `Ш_cyc(Multiplicative V) = 0` is the repository's `ShaCycVanishes V 𝔽₂`. -/
theorem shaCycZero_multiplicative_iff : ShaCycZero (Multiplicative V) ↔ ShaCycVanishes V (ZMod 2) := by
  constructor
  · intro h f hf hcyc
    have := h (toMulCochainT f) ((isCocycleT_iff_isCocycle2 _).mpr hf) fun g =>
      (isCoboundaryOnT_zpowers_iff _ g.toAdd).mpr (hcyc g.toAdd)
    exact (isCoboundaryT_iff_isCoboundary2 _).mp this
  · intro h f hf hcyc
    exact (isCoboundaryT_iff_isCoboundary2 f).mpr (h _ ((isCocycleT_iff_isCocycle2 f).mp hf)
      fun v => (isCoboundaryOnT_zpowers_iff f v).mp (hcyc (.ofAdd v)))

end Abelian

/-! ### Pullbacks -/

section Pullback

variable {E G : Type*} [Group E] [Group G]

/-- The pullback of a cochain along `φ : E →* G`. -/
def pullback (φ : E →* G) (f : G × G → ZMod 2) : E × E → ZMod 2 := fun q => f (φ q.1, φ q.2)

theorem IsCocycleT.pullback {f : G × G → ZMod 2} (hf : IsCocycleT f) (φ : E →* G) :
    IsCocycleT (pullback φ f) := fun a b c => by
  simp only [GaloisGroups.pullback, map_mul]
  exact hf _ _ _

theorem IsCoboundaryT.pullback {f : G × G → ZMod 2} (hf : IsCoboundaryT f) (φ : E →* G) :
    IsCoboundaryT (pullback φ f) := by
  obtain ⟨x, hx⟩ := hf
  exact ⟨fun a => x (φ a), fun a b => by simp only [GaloisGroups.pullback, hx, map_mul]⟩

theorem pullback_comp {K : Type*} [Group K] (ψ : K →* E) (φ : E →* G) (f : G × G → ZMod 2) :
    pullback ψ (pullback φ f) = pullback (φ.comp ψ) f := rfl

/-- A cocycle that is a coboundary on `⟨φ e⟩` pulls back to a coboundary on `⟨e⟩`. -/
theorem IsCoboundaryOnT.pullback_zpowers {f : G × G → ZMod 2} (φ : E →* G) (e : E)
    (hf : IsCoboundaryOnT (Subgroup.zpowers (φ e)) f) :
    IsCoboundaryOnT (Subgroup.zpowers e) (pullback φ f) := by
  obtain ⟨x, hx⟩ := hf
  refine ⟨fun a => x (φ a), fun a ha b hb => ?_⟩
  have hmap : ∀ c ∈ Subgroup.zpowers e, φ c ∈ Subgroup.zpowers (φ e) := by
    intro c hc
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hc
    rw [map_zpow]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) k
  simp only [GaloisGroups.pullback, map_mul]
  exact hx _ (hmap a ha) _ (hmap b hb)

/-- Pulling back along an isomorphism reflects coboundaries. -/
theorem isCoboundaryT_of_pullback_mulEquiv {f : G × G → ZMod 2} (e : E ≃* G)
    (h : IsCoboundaryT (pullback e.toMonoidHom f)) : IsCoboundaryT f := by
  have := h.pullback e.symm.toMonoidHom
  rw [pullback_comp] at this
  have he : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id G := by ext; simp
  rw [he] at this
  exact this

end Pullback

/-! ### Elementary abelian `2`-groups -/

section Elementary

/-- A group is elementary abelian of exponent `2`. -/
def IsElementary (E : Type*) [Group E] : Prop := (∀ a b : E, a * b = b * a) ∧ ∀ a : E, a * a = 1

/-- **`Ш_cyc(E) = 0` for elementary abelian `2`-groups**, multiplicatively. -/
theorem shaCycZero_of_elementary {E : Type*} [Group E] (hE : IsElementary E) : ShaCycZero E := by
  let _ : CommGroup E := { (inferInstance : Group E) with mul_comm := hE.1 }
  let V := Additive E
  have h2 : ∀ x : V, (2 : ℕ) • x = 0 := fun x => by
    rw [two_nsmul]
    show Additive.ofMul (x.toMul * x.toMul) = Additive.ofMul 1
    rw [hE.2]
  let _ : Module (ZMod 2) V := AddCommGroup.zmodModule h2
  have hV := (shaCycZero_multiplicative_iff (V := V)).mpr shaCycVanishes_of_elementary
  -- `Multiplicative (Additive E)` is `E`
  intro f hf hcyc
  exact hV f hf hcyc

theorem isElementary_prod {A B : Type*} [Group A] [Group B] (hA : IsElementary A)
    (hB : IsElementary B) : IsElementary (A × B) :=
  ⟨fun _ _ => Prod.ext (hA.1 _ _) (hB.1 _ _), fun _ => Prod.ext (hA.2 _) (hB.2 _)⟩

end Elementary

end GaloisGroups
